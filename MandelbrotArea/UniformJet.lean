module

public import MandelbrotArea.ShadowCurvature
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A bound with no dependence on the period

The inverse multiplier and the dynamical return each contribute one
second coefficient. After normalization their bounds add to 20.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u : ℂ → ℂ}

namespace Shadow

variable (h : Shadow n a g) (v : ∀ j < n, critical j a ≠ 0)
include h v

public theorem nonzero : deriv (K n g) a ≠ 0 :=
  right_ne_zero_of_mul ((h.raw).symm ▸ centerDerivative_ne h.center v)

public theorem correction :
    deriv (deriv (K n g)) a / (deriv (K n g) a)^2 + 2 =
      2*(deriv (deriv (J n)) a / centerDerivative a n ^ 2 + 1) -
      3*deriv (deriv ((quad a)^[n])) a / (dyn a n)^3 := by
  have y := h.nonzero v
  have d := dyn_before_return v
  have x : 1-deriv g a ≠ 0 := left_ne_zero_of_mul ((h.slope).symm ▸ y)
  rw [← h.raw,h.jets.2,h.slope]
  field_simp
  ring

public theorem bound :
    ‖deriv (deriv (K n g)) a / (deriv (K n g) a)^2 + 2‖ ≤ 20 := by
  have t := parameter_le h.center v
  have m : ‖deriv (deriv ((quad a)^[n])) a / (dyn a n)^3‖ ≤ 4 := by
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr (dyn_before_return v)) _)]
    exact dynamical_le h.center v
  rw [h.correction v,mul_div_assoc]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_two,Complex.norm_ofNat]
  linarith

public theorem normalized :
    ‖deriv (deriv (K n g)) a‖ ≤ 22 * ‖deriv (K n g) a‖^2 := by
  have z : ‖deriv (deriv (K n g)) a / (deriv (K n g) a)^2‖ ≤ 22 := by
    have u := h.bound v
    have q := norm_sub_le (deriv (deriv (K n g)) a / deriv (K n g) a^2 + 2) (2:ℂ)
    rw [add_sub_cancel_right,Complex.norm_two] at q
    linarith
  rwa [norm_div,norm_pow,div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (h.nonzero v)))] at z

end Shadow

end
end MandelbrotArea.Periods.ReturnJet
