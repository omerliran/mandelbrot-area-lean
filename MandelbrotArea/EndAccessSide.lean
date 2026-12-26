module

public import MandelbrotArea.EndAccessBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# The disk side of both boundary lines of a strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx : Type} {S : Layout Idx} {z : ℂ}

private theorem positive_height {w : ℂ} (m : w.im ∈ Ioo (-1:ℝ) 2)
    (h : 0 < (unfoldLevel w).im) : w ∈ band 1 := by
  rw [unfoldLevel, Complex.exp_im, Complex.im_ofReal_mul,
    mul_pos_iff_of_pos_left (Real.exp_pos _)] at h
  constructor
  · by_contra! e
    apply h.not_ge
    apply Real.sin_nonpos_of_nonpos_of_neg_pi_le (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le e)
    simpa using (mul_le_mul_of_nonneg_left m.1.le Real.pi_pos.le)
  · by_contra! e
    have j : 0 ≤ Real.sin (π*w.im - π) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · exact sub_nonneg.mpr (le_mul_of_one_le_right Real.pi_pos.le e)
      · linarith only [mul_lt_mul_of_pos_left m.2 Real.pi_pos]
    rw [Real.sin_sub_pi] at j
    exact h.not_ge (neg_nonneg.mp j)

/-- Near either boundary line, an interior lift has positive imaginary
part in the half-plane coordinate, so its height lies inside the strip. -/
public theorem Side.lift_side (X : Side S) (m : z ∈ fullBand) :
    ∀ᶠ w in 𝓝 z, X.lift w ∈ disk → w ∈ band 1 := by
  have h : z.im ∈ Ioo (-1:ℝ) 2 :=
    ⟨(neg_lt_zero.mpr one_pos).trans_le m.1, m.2.trans_lt one_lt_two⟩
  have e : -1 < (unfoldLevel z).im := (neg_lt_zero.mpr one_pos).trans_le (unfold_nonneg m)
  have c := Complex.continuous_im.continuousAt.comp (unfold_regular z).continuousAt
  filter_upwards [Complex.continuous_im.continuousAt.eventually (isOpen_Ioo.eventually_mem h),
    c.eventually (lt_mem_nhds e)] with w hw l
  intro i
  have den : unfoldLevel w + flatten X.right X.left + Complex.I ≠ 0 := by
    intro eq
    have t := congrArg Complex.im eq
    rw [Complex.add_im, Complex.add_im, X.orient.zero_im, add_zero, Complex.I_im, Complex.zero_im] at t
    change -1 < (unfoldLevel w).im at l
    linarith only [l, t]
  have up := X.orient.up i
  rw [Side.lift, unchannel, target, source, flatten_bend X.orient.right den,
    add_sub_cancel_right] at up
  exact positive_height hw up

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
