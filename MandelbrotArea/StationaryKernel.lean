module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The exponential kernel of period one

Its denominator vanishes precisely on the integer lattice, and its
norm is uniformly bounded outside the middle strip.
-/

open Set Function
open scoped Real
open Complex (I)

namespace MandelbrotArea.Periods.Stationary
noncomputable section

/-- The imaginary period of the exponential. -/
@[expose] public def periodL : ℂ := 2 * π * I

/-- The period-one kernel with residue one at the integers. -/
@[expose] public def periodKernel (z : ℂ) := periodL / (Complex.exp (z*periodL)-1)

public lemma periodL_ne : periodL ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero

public lemma periodL_re (z : ℂ) : (z*periodL).re = -(z.im * (2*π)) := by
  simp [periodL, ← mul_assoc, Complex.mul_im]

public lemma period_exp_norm (z : ℂ) :
    ‖Complex.exp (z*periodL)‖ = Real.exp (-(z.im * (2*π))) := by
  rw [Complex.norm_exp, periodL_re]

public lemma period_exp_eq_one_iff (z : ℂ) :
    Complex.exp (z*periodL) = 1 ↔ z ∈ range (fun m : ℤ ↦ (m:ℂ)) := by
  rw [Complex.exp_eq_one_iff]
  exact exists_congr fun m ↦ (mul_left_inj' periodL_ne).trans eq_comm

public lemma periodKernel_periodic : Periodic periodKernel 1 := by
  intro z
  rw [periodKernel, periodKernel, add_mul, one_mul, Complex.exp_add,
    show Complex.exp periodL = 1 from Complex.exp_two_pi_mul_I, mul_one]

public lemma periodKernel_analytic {z : ℂ} (hz : z ∉ range (fun m : ℤ ↦ (m:ℂ))) :
    AnalyticAt ℂ periodKernel z := by
  have n := sub_ne_zero.mpr (mt (period_exp_eq_one_iff z).mp hz)
  exact analyticAt_const.div ((analyticAt_id.mul analyticAt_const).cexp.sub analyticAt_const) n

public lemma period_exp_gap (z : ℂ) (h : 1 ≤ |z.im|) :
    1/2 ≤ ‖Complex.exp (z*periodL) - 1‖ := by
  have p : 1 ≤ 2*π := by linarith only [Real.pi_gt_three]
  rcases le_abs.mp h with l | l
  · have le : ‖Complex.exp (z*periodL)‖ ≤ 1/2 := by
      rw [period_exp_norm, Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      have m := one_le_mul_of_one_le_of_one_le l p
      linarith only [m, Real.add_one_le_exp (z.im * (2*π))]
    have low := norm_sub_norm_le (1:ℂ) (Complex.exp (z*periodL))
    rw [norm_one, norm_sub_rev] at low
    linarith only [le, low]
  · have ge : 2 ≤ ‖Complex.exp (z*periodL)‖ := by
      rw [period_exp_norm, ← neg_mul]
      have m := one_le_mul_of_one_le_of_one_le l p
      linarith only [m, Real.add_one_le_exp (-z.im * (2*π))]
    have low := norm_sub_norm_le (Complex.exp (z*periodL)) 1
    rw [norm_one] at low
    linarith only [ge, low]

public lemma periodKernel_bound (z : ℂ) (hz : 1 ≤ |z.im|) :
    ‖periodKernel z‖ ≤ 2 * ‖periodL‖ := by
  have e := period_exp_gap z hz
  rw [periodKernel, norm_div, div_le_iff₀ (by linarith only [e])]
  linarith only [mul_le_mul_of_nonneg_left e (norm_nonneg periodL)]

end
end MandelbrotArea.Periods.Stationary
