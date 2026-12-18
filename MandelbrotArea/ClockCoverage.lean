module

public import MandelbrotArea.CenterClock
public import MandelbrotArea.FoldFamilies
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
# Nearest-center gains at the period divided by its logarithm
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

open Cluster

/-- A period-dependent gap gives a bounded number of peers, for every
fixed positive coefficient in front of the period divided by its logarithm. -/
public theorem clock_bunch (v : 0 < K) :
    ∃ q : ℕ, ∀ {c : ℂ} {H : ↑components} {δ : ℝ}, c ∉ attracting →
      Gap c H δ → K * period H ≤ δ * Real.log ((period H:ℝ)+1) →
      Bunch c H (K/2) q := by
  have t := universal_pos
  let ε := K / (112*universalCost)
  obtain ⟨q,h⟩ := cover_count (1+K/2) (show 0 < ε by unfold ε; positivity) 1
  refine ⟨q,?_⟩
  intro c H δ b s e
  let d := dist c (central H).val
  let n := period H-1
  let r := (1+K/2)*d
  have p : 0 < (period H:ℝ) := by exact_mod_cast period_pos H
  have w : 0 < δ := pos_of_mul_pos_left ((mul_pos v p).trans_le e)
    (Real.log_nonneg (by linarith))
  have k : K ≤ δ := by
    apply le_of_mul_le_mul_right _ p
    exact e.trans (mul_le_mul_of_nonneg_left (by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<period H+1)]) w.le)
  have o : 0 < d := center_dist_pos b H
  have l : ball c r ⊆ ball c ((1+δ)*d) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right (by linarith) o.le)
  have z : ¬Grouped (roots c r n) (ε*d) 1 := by
    rintro ⟨I,m,u,g⟩
    obtain ⟨x,i,_⟩ := companion m c
    obtain ⟨y,j,f⟩ := companion m x
    have sub : ball x (δ/2*d) ⊆ ball c ((1+δ)*d) := ball_subset_ball' (by
      have r' := mem_ball.mp (u _ i).1
      unfold r at r'
      linarith only [r',mul_le_mul_of_nonneg_right k o.le])
    have a := uniform_spacing (by positivity : 0 < δ/2*d)
      (fun _ z ↦ s.2 _ (sub z)) (u _ i).2 (u _ j).2 f
    rw [Nat.cast_sub (period_pos H),Nat.cast_one,sub_add_cancel,
      show (period H:ℝ)-1+2 = period H+1 by ring] at a
    have z := g y j x i
    unfold ε at z
    rw [div_mul_eq_mul_div,lt_div_iff₀' (by positivity : 0 < 112*universalCost)] at z
    linarith only [a,mul_lt_mul_of_pos_left z p,mul_le_mul_of_nonneg_right e o.le]
  obtain ⟨I,j,b'⟩ := h o (roots_finite c r n) (fun _ t ↦ (mem_ball.mp t.1).le) z
  exact bunch_of_few s.1 ⟨fun _ w ↦ s.2 _ (l w),I,j,fun _ w x ↦ b' _ ⟨w,x⟩⟩
    o (half_pos v)

public theorem clock_coverage (o : c ∉ attracting) (v : 0 < K) (w : 0 < A)
    (u : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧
      K*((n:ℝ)+1) ≤ gain c n * Real.log ((n:ℝ)+2)) : Ample c := by
  obtain ⟨q,h⟩ := clock_bunch v
  apply equal_coverage o q (half_pos v) w
  refine u.mono ?_
  rintro n ⟨z,e⟩
  have p : 0 < gain c n := pos_of_mul_pos_left
    ((mul_pos v (by positivity)).trans_le e)
    (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n]))
  obtain ⟨j,g⟩ := gap_at_gain o p
  refine ⟨_,(Nat.le_succ _).trans j.ge,h o g ?_,by rwa [j]⟩
  rwa [j,Nat.cast_succ,show (n:ℝ)+1+1=n+2 by ring]

public theorem clock_obstruction (o : c ∉ attracting) (u : ¬Ample c) (v : 0 < K) (w : 0 < A) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A →
      gain c n * Real.log ((n:ℝ)+2) < K*((n:ℝ)+1) := by
  by_contra! t
  exact u (clock_coverage o v w t)

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
