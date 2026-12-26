module

public import MandelbrotArea.OppositeSpanBasic
import Mathlib.Tactic.Ring

/-!
# Real and imaginary parts of the change between opposite intervals
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {p q k : ℝ} {z : ℂ}

public theorem across_im (p q k : ℝ) (z : ℂ) :
    (across p q k z).im = k * (q-p) * z.im / Complex.normSq (z + (p:ℂ)) := by
  simp only [across,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,zero_mul,add_zero,Complex.div_im,Complex.add_re,Complex.add_im]
  ring

public theorem across_re (p q k : ℝ) (z : ℂ) :
    (across p q k z).re = -k * (‖z‖^2 + (p+q) * z.re + p*q) / Complex.normSq (z + (p:ℂ)) := by
  simp only [across,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,zero_mul,sub_zero,Complex.div_re,Complex.add_re,Complex.add_im,
    Complex.sq_norm,Complex.normSq_apply]
  ring

public theorem across_order (s₀ : 0 < k) (j : 0 < z.im) (v : 0 < (across p q k z).im) : p < q := by
  rw [across_im] at v
  apply lt_of_not_ge
  intro e
  exact v.not_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos s₀.le (sub_nonpos.mpr e)) j.le)
    (Complex.normSq_nonneg _))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
