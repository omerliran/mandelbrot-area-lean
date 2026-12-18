module

public import MandelbrotArea.SurgeryBarrierCost
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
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
# Selection of an actual component from scalar derivative sublevels
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Barrier

open Visits

variable {u d e K α β' : ℝ} {Q : ℝ → ℂ} {Z : List ℝ}
  {F G : ℂ → ℂ}

open Sublevel

open scoped Classical

public lemma weighted (s : c ∉ attracting) (p : 0 < t)
    (h : V ∈ roots c n B) (u : t^2 ≤ dist c (central V).val * jac V) :
    t * (((n/period V:ℕ):ℝ) * Real.sqrt (ratio c n B V)) ≤ cost n B V := by
  have a : t^2 * ratio c n B V ≤ allowance n B V := by
    apply (mul_le_mul_of_nonneg_right u (ratio_pos s h).le).trans
    rw [ratio,mul_comm _ (jac V),mul_assoc,mul_div_cancel₀ _
      (center_dist_pos s _).ne',mul_comm]
    exact local_cost h
  have v := Real.sqrt_le_sqrt a
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq p.le] at v
  rw [cost,mul_left_comm]
  exact mul_le_mul_of_nonneg_left v (by positivity)

public theorem contact (s : c ∉ attracting) (p : 0 < n) (v : ‖dyn c n‖ < B)
    (h : 0 < t) (u : 2 * total c n B < t * Real.log (B/‖dyn c n‖)) :
    ∃ V ∈ roots c n B, dist c (central V).val * jac V < t^2 := by
  by_contra! y
  have x := mul_le_mul_of_nonneg_left (logarithmic s p v) h.le
  rw [mul_left_comm,Finset.mul_sum] at x
  exact u.not_ge (x.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun _ m ↦ weighted s h m (y _ m))) (by norm_num)))

public theorem chart (s : c ∉ attracting) (p : 0 < n) (v : ‖dyn c n‖ < B)
    (h : 0 < t) (u : 2 * total c n B < t * Real.log (B/‖dyn c n‖)) :
    ∃ V ∈ roots c n B, Distortion.Chart c V (1/(4*t^2)) (16*π) := by
  obtain ⟨V,j,k⟩ := contact s p v h u
  exact ⟨V,j,chart_at_center s (sq_pos_of_pos h) k.le⟩

end Barrier

end
end MandelbrotArea.Periods.Surgery
