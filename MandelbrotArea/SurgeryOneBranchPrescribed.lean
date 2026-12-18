module

public import MandelbrotArea.SurgeryOneBranchOrbitShield
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A center on every sufficiently close precritical branch of a prescribed depth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OneBranch

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity


@[expose] public def Near (c : ℂ) (m : ℕ) (L : ℝ) (z : ℂ) :=
  ∀ y, Earlier c m y → dist z c ≤ L*dist y c

public theorem prescribed (s : c ∈ exceptional) (w : ¬Ample c) (a : 1 ≤ A)
    (e : 0 < δ) (t : δ ≤ 1) (v : 1 ≤ L) :
    ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p → Low c A (p+m) →
      Stage c H m δ → ∀ i < m, ∀ g, Pull c ((1+δ)*dist c (central H).val) i g →
      Near c m L (g c) → ∃ G : ↑components, period G = p+i+1 ∧
        dist c (central G).val < (1+δ)*dist c (central H).val ∧
        critical p (central G).val = g (central G).val := by
  let C := Younger.scale (4/δ+2)
  have b : 1 ≤ C := Younger.scale_one _
  obtain ⟨K,k,u⟩ := Cascade.root a e
  obtain ⟨N,f⟩ := eventually_atTop.1 (u s w)
  filter_upwards [eventually_ge_atTop (N+2),
    shielded s w a e t (one_le_mul_of_one_le_of_one_le b v) (le_max_left 1 (L*K)) 0]
    with p d z
  rintro H m rfl h U₀ i l g j r
  by_contra! q
  have no (x) (y : x ∈ ball c ((1+δ)*dist c (central H).val)) :
      critical (period H) x ≠ g x := by
    intro V
    obtain ⟨G,b,rfl⟩ := exact_period U₀.short U₀.initial l j y V
    exact q G b (by rwa [dist_comm,← mem_ball]) V
  have D := center_dist_pos s.2 H
  have n := U₀.omitted s.2 e t l j no c (mem_closedBall_self (by positivity))
  have T : Shield c H m (C*L) := fun x E ↦ n.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (r x E) (zero_le_one.trans b))
  have X := f (period H-1) (by omega) (U₀.first_only.gain s.2 e (by omega))
  rw [Nat.sub_add_cancel (period_pos H)] at X
  obtain ⟨x,E,P⟩ := X m h
  apply z H m rfl h U₀ T
  refine ⟨i,l,g,j,?_,∅,le_rfl,fun _ y g ↦ (no _ y g).elim⟩
  apply (r _ E).trans
  apply (mul_le_mul_of_nonneg_left P.le (zero_le_one.trans v)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

end OneBranch

end
end MandelbrotArea.Periods.Surgery
