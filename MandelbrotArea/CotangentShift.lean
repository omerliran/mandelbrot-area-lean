module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The cotangent constant on the horizontal line of height one

The bilateral series at (1+i)/2 is absolutely convergent. Pair
the terms indexed by k and -k-1 to obtain a real series over odd
positive arguments.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.PositiveZeta
noncomputable section


open Complex

@[expose] public def factor : ℝ := π^2/(8*Real.cosh (π/2)^2)

public theorem factor_pos : 0 < factor := by
  have := Real.cosh_pos (π/2)
  unfold factor
  positivity

private def w : ℂ := (1+I)/2

private lemma upper : w ∈ UpperHalfPlane.upperHalfPlaneSet := by
  change 0 < w.im
  norm_num [w,div_ofNat_im]

private lemma trig :
    Complex.sin (π*w) = (Real.cosh (π/2) : ℂ) := by
  rw [show (π:ℂ)*w = π/2 + (π/2:ℂ)*I by unfold w; ring,Complex.sin_add,
    Complex.sin_pi_div_two,Complex.cos_pi_div_two,Complex.cos_mul_I]
  push_cast
  ring

private lemma slope :
    deriv (fun z : ℂ ↦ π * Complex.cot (π * z)) w = -(8*(factor:ℂ)) := by
  have y : Complex.sin (π*w) ≠ 0 := by rw [trig]; exact ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have m := (hasDerivAt_id' w).const_mul (π:ℂ)
  have h := ((m.ccos.fun_div m.csin y).const_mul (π:ℂ)).deriv
  simp only [Complex.cot_eq_cos_div_sin]
  rw [h]
  have t := Complex.sin_sq_add_cos_sq (π*w)
  rw [show -Complex.sin (π*w) * (π * 1) * Complex.sin (π*w) -
    Complex.cos (π*w) * (Complex.cos (π*w) * (π * 1)) = -(π:ℂ) by
    linear_combination -(π:ℂ)*t,trig]
  unfold factor
  push_cast
  ring

private lemma bilateral :
    HasSum (fun j : ℤ ↦ 1/(w+j)^2) (8*(factor:ℂ)) := by
  have h := iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow
    (show 1 ≤ (1:ℕ) from le_rfl) upper
  rw [iteratedDerivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet upper,
    iteratedDeriv_one,slope] at h
  norm_num at h
  have u : (∑' j : ℤ, 1/(w+j)^2) = 8*(factor:ℂ) := by simpa using h.symm
  have t : Summable (fun j : ℤ ↦ 1/(w+j)^2) := by
    by_contra q
    have a := tsum_eq_zero_of_not_summable q
    rw [u] at a
    exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr factor_pos.ne') a
  exact u ▸ t.hasSum

private lemma real_part (x : ℝ) :
    (1/(((x:ℂ)+I)/2)^2).re = 4*((x^2-1)/(x^2+1)^2) := by
  rw [div_pow,one_div_div,Complex.div_re,map_pow]
  norm_num [Complex.normSq_apply,pow_two]
  ring

public theorem constant_sum :
    HasSum (fun j : ℕ ↦ ((2*(j:ℝ)+1)^2-1)/((2*(j:ℝ)+1)^2+1)^2) factor := by
  have b := (Complex.hasSum_re bilateral.nat_add_neg_add_one).div_const 8
  rw [show (8*(factor:ℂ)).re/8 = factor by simp] at b
  refine b.congr_fun fun j ↦ ?_
  rw [Complex.add_re, show w + (↑(j:ℤ):ℂ) = (↑(2*(j:ℝ)+1)+I)/2 by
    unfold w; push_cast; ring,
    show w + (↑(-(↑j+1):ℤ):ℂ) = (↑(-(2*(j:ℝ)+1))+I)/2 by unfold w; push_cast; ring,
    real_part,real_part,neg_sq]
  ring

end
end MandelbrotArea.PositiveZeta
