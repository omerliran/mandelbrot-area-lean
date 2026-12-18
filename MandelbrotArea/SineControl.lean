module

public import MandelbrotArea.TriangleGuard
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
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Sine on a disk and on a horizontal strip
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g h : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

public lemma small_sin (h : |x| ≤ 2/3) :
    |x| ≤ |Real.sin (π*x)| := by
  by_cases p : |x| ≤ 1/2
  · linarith [near_zero p,abs_nonneg x]
  have d : |1 - (|x|)| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have e := near_zero d
  rw [mul_sub,mul_one,Real.sin_pi_sub,abs_of_nonneg (by linarith : 0 ≤ 1-|x|)] at e
  have m : |Real.sin (π*|x|)| = |Real.sin (π*x)| := by
    rcases le_total 0 x with a | a
    · rw [abs_of_nonneg a]
    rw [abs_of_nonpos a,mul_neg,Real.sin_neg,abs_neg]
  linarith

public lemma sin_cart (z : ℂ) :
    Complex.sin z = (Real.sin z.re * Real.cosh z.im:ℝ) +
      (Real.cos z.re * Real.sinh z.im:ℝ)*I := by
  push_cast
  conv_lhs => rw [show z = z.re + z.im*I from (Complex.re_add_im z).symm]
  rw [Complex.sin_add,Complex.cos_mul_I,Complex.sin_mul_I,mul_assoc]

public lemma sin_sq_norm (z : ℂ) :
    ‖Complex.sin z‖^2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,sin_cart]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,
    Complex.mul_I_im,neg_zero,add_zero,zero_add,← sq,mul_pow,Real.cosh_sq]
  linear_combination Real.sinh z.im ^ 2 * Real.sin_sq_add_cos_sq z.re

public lemma local_sin (d : ‖z‖ ≤ 2/3) : ‖z‖ ≤ ‖Complex.sin (π*z)‖ := by
  have a := pow_le_pow_left₀ (abs_nonneg _) (small_sin ((Complex.abs_re_le_norm z).trans d)) 2
  rw [sq_abs,sq_abs] at a
  have m : |z.im| ≤ |Real.sinh (π*z.im)| := by
    have e : |Real.sinh (π*z.im)| = Real.sinh (π*|z.im|) := by
      rcases le_total 0 z.im with l | l
      · rw [abs_of_nonneg l,abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg Real.pi_pos.le l))]
      rw [abs_of_nonpos l,mul_neg,Real.sinh_neg,
        abs_of_nonpos (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le l))]
    rw [e]
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three] :
      (1:ℝ) ≤ π)).trans (Real.self_le_sinh_iff.mpr (by positivity))
  have b := pow_le_pow_left₀ (abs_nonneg _) m 2
  rw [sq_abs,sq_abs] at b
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sin_sq_norm,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,add_zero]
  linarith

public lemma sinh_small (h : |x| ≤ 1) : |Real.sinh x| ≤ 2*|x| := by
  have v := Real.abs_exp_sub_one_le (show |-x| ≤ 1 by rwa [abs_neg])
  rw [abs_neg] at v
  rw [Real.sinh_eq,abs_le]
  constructor <;> linarith [abs_le.mp (Real.abs_exp_sub_one_le h),abs_le.mp v]

public lemma sine_im (v : |z.im| ≤ 1) : |(Complex.sin z).im| ≤ 2*|z.im| := by
  rw [sin_cart]
  simp only [Complex.add_im,Complex.ofReal_im,zero_add,Complex.mul_I_im,Complex.ofReal_re,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (sinh_small v)

public lemma sine_bound (v : |z.im| ≤ 1) : ‖Complex.sin z‖ ≤ 3 := by
  have t := (sinh_small v).trans (by linarith : 2*|z.im| ≤ 2)
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sin_sq_norm]
  nlinarith [abs_le.mp (Real.abs_sin_le_one z.re),abs_le.mp t]

public lemma cos_bound (v : |z.im| ≤ 1) : ‖Complex.cos z‖ ≤ 3 := by
  rw [← Complex.sin_add_pi_div_two]
  exact sine_bound (by simpa using v)

public lemma periodic_norm (n : ℕ) (z : ℂ) :
    ‖Complex.sin (π*(z-(n:ℂ)))‖ = ‖Complex.sin (π*z)‖ := by
  have a : Complex.sin ((n:ℂ)*π) = 0 := by
    simpa only [Complex.ofReal_sin,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_zero] using congrArg Complex.ofReal (Real.sin_nat_mul_pi n)
  have b : ‖Complex.cos ((n:ℂ)*π)‖ = 1 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_cos,
      Complex.norm_real,Real.norm_eq_abs,Real.cos_nat_mul_pi,abs_pow,abs_neg,abs_one,one_pow]
  rw [show (π:ℂ)*(z-n) = (π:ℂ)*z - n*π by ring,Complex.sin_sub,a,mul_zero,sub_zero,
    norm_mul,b,mul_one]

end
end MandelbrotArea.AnalyticSum
