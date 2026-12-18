module

public import MandelbrotArea.ContourCells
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform logarithm estimates in a cell
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

namespace Cell
variable (h : Cell k n z)
include h

public lemma shift :
    dist (coord k z) (↑(Real.log z.re - offset k)) * z.re ≤ 2 := by
  let u := (z-(z.re:ℂ))/(z.re:ℂ)
  have p := h.pos
  have a : (z.re:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  have m : ‖u‖ = |z.im|/z.re := by
    unfold u
    rw [norm_div,← dist_eq_norm,Complex.dist_of_re_eq (by simp),Complex.ofReal_im,
      dist_zero_right,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  have t : ‖u‖*z.re ≤ 1 := by rw [m,div_mul_cancel₀ _ p.ne']; exact h.height
  have q : ‖u‖ ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ p
    linarith [h.big]
  have v : (z.re:ℂ)*(1+u) = z := by unfold u; field_simp; ring
  have b : 1+u ≠ 0 := fun e ↦ h.ne (by rw [← v,e,mul_zero])
  have e : Complex.log z = (Real.log z.re:ℂ)+Complex.log (1+u) :=
    (congrArg Complex.log v.symm).trans (Complex.log_ofReal_mul p b)
  rw [coord,e,Complex.ofReal_sub,dist_eq_norm,show
    (Real.log z.re:ℂ)+Complex.log (1+u)-offset k - (Real.log z.re-offset k:ℂ)
    = Complex.log (1+u) by ring]
  linarith [mul_le_mul_of_nonneg_right (Complex.norm_log_one_add_half_le_self q) p.le]

public lemma small : dist (coord k z) (↑(Real.log z.re - offset k)) ≤ 1/6 := by
  apply le_of_mul_le_mul_right _ h.pos
  linarith [h.big,h.shift]

public lemma spread : ‖coord k z - (n:ℂ)‖ ≤ 2/3 := by
  rw [← dist_eq_norm]
  apply (dist_triangle _ (↑(Real.log z.re - offset k):ℂ) _).trans
  have a : dist (↑(Real.log z.re-offset k):ℂ) (n:ℂ) ≤ 1/2 := by
    rw [← Complex.ofReal_natCast,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact h.span
  linarith [h.small]

public lemma y_shift : |(coord k z).im| * z.re ≤ 2 := by
  have q := Complex.abs_im_le_norm (coord k z - ↑(Real.log z.re-offset k))
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero,← dist_eq_norm] at q
  exact (mul_le_mul_of_nonneg_right q h.pos.le).trans h.shift

public lemma angle_shift : |((π:ℂ)*coord k z).im| * z.re ≤ 8 := by
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul,
    abs_of_pos Real.pi_pos,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h.y_shift Real.pi_pos.le).trans (by linarith [Real.pi_lt_four])

public lemma angle_height : |((π:ℂ)*coord k z).im| ≤ 1 := by
  apply le_of_mul_le_mul_right _ h.pos
  linarith [h.angle_shift,h.big]

public lemma wave_im : |(wave k z).im| ≤ 19 := by
  let a := (π:ℂ)*coord k z
  have p : 0 < z.re := h.pos
  have b := mul_le_mul_of_nonneg_right (sine_im h.angle_height) p.le
  have v : |(Complex.sin a).re| ≤ 3 :=
    (Complex.abs_re_le_norm _).trans (sine_bound h.angle_height)
  rw [wave,Complex.mul_im]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos p]
  linarith [h.angle_shift, mul_le_mul h.height v (abs_nonneg _) zero_le_one]

end Cell

end
end MandelbrotArea.AnalyticSum
