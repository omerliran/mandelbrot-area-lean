module

public import MandelbrotArea.ShoreChartBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Cayley coordinate sends the disk to the upper half-plane
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {b z w : ℂ}

public theorem flatten_im (q : ‖b‖ = 1) (z : ℂ) :
    (flatten b z).im = (1 - ‖z‖^2)/‖b-z‖^2 := by
  have e := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := z)) b
  simpa [flatten,mul_div_assoc,Complex.mul_im,poissonKernel_def,herglotzRieszKernel_def,q]
    using e.symm

public theorem bend_norm (q : ‖b‖ = 1) (w : ℂ) :
    ‖bend b w‖^2 = (‖w‖^2 + 1 - 2*w.im)/(‖w‖^2 + 1 + 2*w.im) := by
  rw [bend,norm_div,norm_mul,q,one_mul,div_pow]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.add_re,
    Complex.sub_im,Complex.add_im,Complex.I_re,Complex.I_im]
  congr 1 <;> ring

public theorem flatten_pos (q : ‖b‖ = 1) (i : z ∈ disk) : 0 < (flatten b z).im := by
  have m := mem_ball_zero_iff.mp i
  have ne : b ≠ z := fun e => m.ne (e ▸ q)
  rw [flatten_im q]
  exact div_pos (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) m (by decide)))
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))

public theorem bend_inside (q : ‖b‖ = 1) (i : 0 < w.im) : bend b w ∈ disk := by
  apply mem_ball_zero_iff.mpr
  apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
  rw [bend_norm q,one_pow,div_lt_one (by linarith [sq_nonneg ‖w‖])]
  linarith

public theorem arcPoint_unit (q : ‖b‖ = 1) (s : ℝ) : ‖arcPoint b s‖ = 1 := by
  have h := bend_norm q (s:ℂ)
  rw [Complex.ofReal_im,mul_zero,sub_zero,add_zero,
    div_self (by linarith [sq_nonneg ‖(s:ℂ)‖])] at h
  unfold arcPoint
  nlinarith [norm_nonneg (bend b (s:ℂ))]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
