module

public import MandelbrotArea.StripCollarBasic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Regularity and range of the exponential collar coordinate
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {z : ℂ} {ε : ℝ}

private theorem wind_factor : -(2 * π * Complex.I) ≠ 0 :=
  neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)

public theorem wind_simple (x : ℂ) : deriv wind x ≠ 0 := by
  have h := ((hasDerivAt_id' x).const_mul (-(2 * π * Complex.I))).cexp
  unfold wind
  rw [h.deriv,mul_one]
  exact mul_ne_zero (Complex.exp_ne_zero _) wind_factor

private theorem wind_preimage (i : z ≠ 0) : ∃ x, wind x = z := by
  refine ⟨Complex.log z / (-(2 * π * Complex.I)),?_⟩
  rw [wind,mul_div_cancel₀ _ wind_factor,Complex.exp_log i]

public theorem wind_onto (i : ‖z‖ = 1) : ∃ x ∈ axis, wind x = z := by
  obtain ⟨x,rfl⟩ := wind_preimage (norm_pos_iff.mp (zero_lt_one.trans_eq i.symm))
  rw [wind_norm,Real.exp_eq_one_iff] at i
  exact ⟨x,(mul_eq_zero.mp i).resolve_left (mul_pos zero_lt_two Real.pi_pos).ne',rfl⟩

public theorem wind_band (i : 1 < ‖z‖) (h : ‖z‖ < Real.exp (2 * π * ε)) :
    ∃ x ∈ band ε, wind x = z := by
  obtain ⟨x,rfl⟩ := wind_preimage (norm_pos_iff.mp (zero_lt_one.trans i))
  have p := mul_pos zero_lt_two Real.pi_pos
  rw [wind_norm,Real.one_lt_exp_iff,mul_pos_iff_of_pos_left p] at i
  rw [wind_norm,Real.exp_lt_exp,mul_lt_mul_iff_right₀ p] at h
  exact ⟨x,⟨i,h⟩,rfl⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
