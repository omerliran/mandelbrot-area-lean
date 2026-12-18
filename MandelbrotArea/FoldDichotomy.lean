module

public import MandelbrotArea.FoldCloud
public import MandelbrotArea.FoldAllowance
public import MandelbrotArea.FoldCoverage
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Coverage at separated periods unless many centers simultaneously miss a
whole annulus of targets and have many earlier connected pullbacks.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Folds
variable {V : Set ℂ} {J : Finset ℕ} {φ ψ : ℂ → ℂ}

open Preimages

@[expose] public def Obstruction (a : ℂ) (n : ℕ) (L : ℝ) (m : ℕ) : Prop :=
  FirstHit a n ∧ ∃ i, i+1 < n ∧
    (∀ y, y ≠ 0 → Earlier a (n-i) y → L < |Real.log (‖critical i a‖/‖y‖)|) ∧
    ∃ J : Finset ℕ, m < J.card ∧ ∀ j ∈ J, Encounter a a i (2*‖critical i a‖) j

public lemma obstruction (p : FirstHit a n) (h : ¬Choice a n L m) : Obstruction a n L m := by
  unfold Choice Target Sparse at h
  push Not at h
  obtain ⟨i,k,g,J,b,t⟩ := h
  exact ⟨p,i,k,g,J,t,b⟩

@[expose] public def Region (c : ℂ) (H : ↑components) (δ L : ℝ) (m : ℕ) :=
  {x ∈ ball c ((1+δ/2)*dist c (central H).val) | Obstruction x (period H-1) L m}

@[expose] public def Concentrated (c : ℂ) (H : ↑components) (δ L : ℝ) (m k : ℕ) :=
  {x ∈ ball c ((1+δ/2)*dist c (central H).val) |
    FirstHit x (period H-1) ∧ ¬Allowance x (period H-1) L m k}

public theorem simultaneous (p : 0 < δ) (e : 0 < ε) (v : 0 ≤ L) (m q k₀ : ℕ) :
    ∃ N, ∀ {c : ℂ} {H : ↑components}, c ∉ attracting → Gap c H δ →
      Bunch c H (δ/2) N ∨ Grouped (Concentrated c H δ L m k₀) (ε*dist c (central H).val) q := by
  have w : 0 < Preimages.cost (scaleCost L m k₀) :=
    one_pos.trans_le (cost_large (scale_one v m k₀))
  let η := min ε (δ/2 / Preimages.cost (scaleCost L m k₀))
  have ep : 0 < η := by unfold η; positivity
  obtain ⟨N,h⟩ := cover_count (1+δ/2) ep (q+1)
  refine ⟨N,?_⟩
  intro c H b s
  let d := dist c (central H).val
  let n := period H-1
  let r := (1+δ/2)*d
  have o : 0 < d := center_dist_pos b H
  have l : ball c r ⊆ ball c ((1+δ)*d) :=
    ball_subset_ball (by unfold r; nlinarith)
  by_cases t : Grouped (roots c r n) (η*d) (q+1)
  · obtain ⟨I,y,u,g⟩ := t
    right
    refine ⟨I,by omega,?_,fun _ i _ j ↦ (g _ i _ j).trans_le
      (mul_le_mul_of_nonneg_right (min_le_left _ _) o.le)⟩
    intro x k
    have z := u _ k
    refine ⟨z.1,⟨z.2,s.2 _ (l z.1)⟩,?_⟩
    intro a
    obtain ⟨y,i,f⟩ := companion (by omega : 1 < I.card) x
    have sub : ball x (δ/2*d) ⊆ ball c ((1+δ)*d) := ball_subset_ball' (by
      have r' := mem_ball.mp z.1
      unfold r at r'
      linarith only [r'])
    have d' := Allowance.separation (by positivity : 0 < δ/2*d)
      (fun _ j ↦ s.2 _ (sub j)) z.2 (u _ i).2 f v a
    have j := (g _ i _ k).trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) o.le)
    rw [div_mul_eq_mul_div,lt_div_iff₀' w] at j
    exact j.not_ge d'
  obtain ⟨I,j,b'⟩ := h o (roots_finite c r n) (fun _ t ↦ (mem_ball.mp t.1).le) t
  exact Or.inl (bunch_of_few s.1 ⟨fun _ z ↦ s.2 _ (l z),I,j,fun _ z x ↦ b' _ ⟨z,x⟩⟩
    o (half_pos p))

public theorem alternatives (p : 0 < δ) (e : 0 < ε) (v : 0 ≤ L) (m q : ℕ) :
    ∃ N, ∀ {c : ℂ} {H : ↑components}, c ∉ attracting → Gap c H δ →
      Bunch c H (δ/2) N ∨ Grouped (Region c H δ L m) (ε*dist c (central H).val) q := by
  obtain ⟨N,u⟩ := simultaneous p e v m q 0
  refine ⟨N,fun o g ↦ (u o g).imp_right ?_⟩
  rintro ⟨I,y,h,d⟩
  refine ⟨I,y,fun x w ↦ ⟨(h x w).1,obstruction (h x w).2.1 ?_⟩,d⟩
  intro s
  apply (h x w).2.2
  intro J l
  suffices J = ∅ by simp [this]
  exact Finset.eq_empty_iff_forall_notMem.mpr fun j b ↦
    (s j (l j b).1).elim (l j b).2.1 (l j b).2.2

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
