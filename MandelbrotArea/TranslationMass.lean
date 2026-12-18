module

public import MandelbrotArea.GaussianAreas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The ordinary mass of the translated kernel

Taking the imaginary part of the partial fraction expansion of
the cotangent gives the common mass of all even translations.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.HeightZeta
noncomputable section

open PositiveZeta PolynomialGrid


@[expose] public def base : ℝ := π * Real.sinh (π/2) / (4 * Real.cosh (π/2))

open Complex

private def w : ℂ := (1+I)/2

private lemma cot :
    (π * Complex.cot (π*w) : ℂ).im = -4 * base := by
  rw [Complex.cot_eq_cos_div_sin,show (π:ℂ)*w = π/2 + (π/2:ℂ)*I by unfold w; ring,
    Complex.cos_add,Complex.sin_add,Complex.cos_pi_div_two,Complex.sin_pi_div_two,
    Complex.sin_mul_I,Complex.cos_mul_I]
  rw [show (π/2:ℂ) = ((π/2:ℝ):ℂ) by push_cast; rfl,← ofReal_sinh,← ofReal_cosh]
  rw [zero_mul,one_mul,zero_sub,one_mul,zero_mul,add_zero,Complex.mul_im,ofReal_re,ofReal_im,
    zero_mul,add_zero,Complex.div_ofReal_im,neg_im,mul_I_im,ofReal_re,base]
  ring

private lemma value (x : ℝ) :
    (1 / (((x:ℂ)+I)/2)).im = -2 * even x := by
  rw [div_div_eq_mul_div,Complex.div_im]
  norm_num [Complex.normSq_apply,even,pow_two]
  ring

public theorem even_mass : HasSum (fun k ↦ even (point k)) base := by
  have h : w ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < w.im; norm_num [w,div_ofNat_im]
  have l := UpperHalfPlane.coe_mem_integerComplement ⟨w,h⟩
  have t : HasSum (fun n : ℕ ↦ 1 / (w-(n+1)) + 1 / (w+(n+1)))
      (π * Complex.cot (π*w) - 1/w) :=
    (summable_cotTerm l).hasSum_iff.mpr (cot_series_rep' l).symm
  have e : (1/w).im = -2 * even (point 0) := by simpa [w,point] using value 1
  have u := Complex.hasSum_im t
  rw [Complex.sub_im,cot,e] at u
  have z := (even_sum.hasSum.add ((hasSum_nat_add_iff' 1).mpr even_sum.hasSum)).mul_left (-2)
  have g := u.unique (z.congr_fun (by
    intro n
    rw [Complex.add_im,show w-(n+1) = (↑(-point n)+I)/2 by unfold w point; push_cast; ring,
      show w+(n+1) = (↑(point (n+1))+I)/2 by unfold w point; push_cast; ring,
      value,value,even,neg_sq]
    simp only [even]
    ring))
  rw [Finset.sum_range_one] at g
  exact even_sum.hasSum_iff.mpr (by linarith)

@[expose] public def companion (t : ℤ) (k : ℕ) : ℝ :=
  (point k ^ 2 + 1 + (2*(t:ℝ))^2) /
    (((point k-2*t)^2+1)*((point k+2*t)^2+1))

public theorem companion_sum (t : ℤ) : HasSum (companion t) base := by
  have s := (pair_even t.natAbs).div_const 2
  rw [even_mass.tsum_eq,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at s
  refine s.congr_fun fun k ↦ ?_
  simp only [paired,companion,even,one_mul]
  rw [show (t.natAbs:ℝ) = |(t:ℝ)| by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]]
  rcases le_total 0 (t:ℝ) with h|h
  · rw [abs_of_nonneg h]
    field_simp
    ring
  · rw [abs_of_nonpos h]
    field_simp
    ring

end
end MandelbrotArea.HeightZeta
