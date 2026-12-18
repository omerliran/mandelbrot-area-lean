module

public import MandelbrotArea.RescaleEndpoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# The return modulus from univalence alone
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Branch
variable (h : Branch c n q B d)
include h

public lemma prefix_injective (l : i ≤ q) :
    InjOn ((quad c)^[i]) (ball c (B*d)) := by
  intro x a y b e
  apply h.univalent a b
  rw [← Nat.sub_add_cancel l,iterate_add_apply,iterate_add_apply,e]

public lemma slope_bound (l : i < q) :
    B*d*‖dyn c i‖ ≤ 4*‖critical i c‖ := by
  by_contra! v
  have u : (0:ℂ) ∈ ball ((quad c)^[i] c)
      (B*d * ‖deriv ((quad c)^[i]) c‖ / 4) := by
    rw [mem_ball,dist_zero_left,(state c c i).2.deriv,← critical_eq]
    change ‖critical i c‖ < B*d*‖dyn c i‖/4
    linarith only [v]
  obtain ⟨y,t,z⟩ := koebe_quarter' ((iterate_entire c i).mono (subset_univ _))
    (h.prefix_injective l.le) u
  exact h.early_free l t z

public theorem small (s : c ∈ M) (l : 0 < q) : B^2*‖critical q c‖ ≤ 64 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  have t := h.slope_bound (Nat.lt_succ_self i)
  have a := h.offset
  have k : 0 ≤ B := by linarith only [h.large]
  rw [critical_step] at a
  linarith only [mul_le_mul_of_nonneg_left a k,
    mul_le_mul_of_nonneg_right t (norm_nonneg (critical i c)),
    pow_le_pow_left₀ (norm_nonneg _) (critical_bound s i) 2]

end Branch

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
