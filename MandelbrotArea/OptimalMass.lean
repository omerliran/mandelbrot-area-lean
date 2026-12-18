module

public import MandelbrotArea.OptimalOrbit
public import MandelbrotArea.DiametricOrbit
public import MandelbrotArea.CubicCenter
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Real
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A common derivative estimate for inverse mass, parameter motion and area
-/
open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section

namespace Optimal

open Real
variable {x y t b u v s r R : ℝ} {c : ℂ} {n i j m : ℕ}

open Expansion Julia Envelope Recurrence MeasureTheory

/-- We allow different estimates on real and nonreal parameters. -/
@[expose] public def Control (c : ℂ) (t : ℝ) :=
  0 ≤ t ∧ ∀ n, NoShort c n → ‖(dyn c n)⁻¹‖ ≤ ((n:ℝ)+1)^t

public theorem complex_control (c : ℂ) : Control c exponent :=
  ⟨exponent_pos.le,fun _ h ↦ inverse h⟩

public theorem real_control (x : ℝ) : Control x (28/13) :=
  ⟨by norm_num,fun _ h ↦ Diametric.inverse h⟩

public theorem Control.mass (h : Control c t) (s : NoShort c n) :
    weights c n ≤ ((n:ℝ)+1)^(t+1) := by
  unfold weights
  apply le_trans (b:=∑ _i ∈ Finset.range (n+1), ((n:ℝ)+1)^t)
  · apply Finset.sum_le_sum
    intro i v
    have e : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp v)
    rw [← norm_inv]
    exact (h.2 i (s.weaken e)).trans (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.add_le_add_right e 1) h.1)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [Real.rpow_add_one (by positivity),mul_comm]

public theorem Control.parameter (h : Control c t) (s : NoShort c n) :
    ‖deriv (critical n) c‖ ≤ ‖dyn c n‖ * ((n:ℝ)+1)^(t+1) :=
  (parameter_upper s.nonzero).trans (mul_le_mul_of_nonneg_left (h.mass s) (norm_nonneg _))

variable (H : ↑components)

public theorem center_bound (h : Control (central H) t) :
    jac H ≤ 2*(period H:ℝ)^(t+1) * ‖dyn (central H) (period H - 1)‖^2 := by
  have d := h.parameter (before H (Dirichlet.center_in H))
  rw [show ((period H-1:ℕ):ℝ)+1 = period H by
    exact_mod_cast Nat.sub_add_cancel (period_pos H)] at d
  rw [jac,centerDerivative,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  exact (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 2*‖dyn (central H) (period H-1)‖)).trans
    (le_of_eq (by ring))

public theorem orbit_area (h : Control (central H) t) :
    π ≤ 4*(period H:ℝ)^(2*t+2) * ‖dyn (central H) (period H - 1)‖^4 * volume.real H.val := by
  refine (center_estimate H).2.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  refine (pow_le_pow_left₀ (norm_nonneg _) (center_bound H h) 2).trans (le_of_eq ?_)
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (t+1)*↑(2:ℕ) = 2*t+2 by push_cast;ring]
  ring

end Optimal

end
end MandelbrotArea.Periods.Renorm.Visits
