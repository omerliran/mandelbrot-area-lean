module

public import MandelbrotArea.ShoreStripBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The exponential on the open strip and its two boundary lines
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {z w : ℂ}

public theorem unfold_up (i : z ∈ band 1) : 0 < (unfoldLevel z).im := by
  rw [unfoldLevel,Complex.exp_im]
  apply mul_pos (Real.exp_pos _)
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos i.1)
    (mul_lt_of_lt_one_right Real.pi_pos i.2)

public theorem unfold_real (i : z ∈ axis) :
    ∃ t : ℝ, 0 < t ∧ unfoldLevel z = t := by
  have e : z.im = 0 := i
  refine ⟨Real.exp (π*z.re),Real.exp_pos _,?_⟩
  apply Complex.ext <;> simp [unfoldLevel,Complex.exp_re,Complex.exp_im,
    Complex.mul_re,Complex.mul_im,e]

public theorem unfold_lid (e : z.im = 1) :
    ∃ t : ℝ, t < 0 ∧ unfoldLevel z = t := by
  refine ⟨-Real.exp (π*z.re),neg_neg_of_pos (Real.exp_pos _),?_⟩
  apply Complex.ext <;> simp [unfoldLevel,Complex.exp_re,Complex.exp_im,
    Complex.mul_re,Complex.mul_im,e]

public theorem unfold_regular (z : ℂ) : AnalyticAt ℂ unfoldLevel z :=
  (analyticAt_const.mul analyticAt_id).cexp

public theorem unfold_reverse (j : w ≠ 0) : unfoldLevel (level w) = w := by
  rw [unfoldLevel,level,mul_comm,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
    Complex.exp_log j]

public theorem level_reverse (i : z ∈ band 1 ∨ z ∈ axis ∨ z.im = 1) :
    level (unfoldLevel z) = z := by
  have b : 0 ≤ z.im ∧ z.im ≤ 1 := by
    rcases i with h|h|h
    · exact ⟨h.1.le,h.2.le⟩
    · rw [show z.im = 0 from h]
      exact ⟨le_rfl,zero_le_one⟩
    rw [h]
    exact ⟨zero_le_one,le_rfl⟩
  have im : ((π:ℂ)*z).im = π*z.im := by simp [Complex.mul_im]
  have lo := (neg_lt_zero.mpr Real.pi_pos).trans_le (mul_nonneg Real.pi_pos.le b.1)
  have hi := mul_le_of_le_one_right Real.pi_pos.le b.2
  rw [level,unfoldLevel,Complex.log_exp (im.symm ▸ lo) (im.symm ▸ hi),
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
