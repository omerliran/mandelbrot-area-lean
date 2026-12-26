module

public import MandelbrotArea.StripBarrierInt
public import MandelbrotArea.StripBarrierLine
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A uniform upper bound on the inverse of the top line
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {f g : ℂ → ℂ} {p q s t u v a b c r : ℝ} {x y z : ℂ} {n : ℤ}
/-- Reduce in the target regardless of the orientation of its
translation, and lift that translation to the source. -/
public theorem StripWindow.cap (d : StripWindow f p q a b) :
    ∃ t < (1:ℝ), ∀ z ∈ band 1, (f z).im = b → z.im ≤ t := by
  obtain ⟨t,l,k⟩ := d.segment
  refine ⟨t,l,fun z m e => ?_⟩
  obtain ⟨n,u,h,r⟩ := reduce_point (abs_pos.mpr d.nonzero) (f z)
  obtain ⟨j,v⟩ : ∃ j : ℤ, (j:ℂ)*(q:ℂ) = (n:ℂ)*((|q|:ℝ):ℂ) := by
    rcases le_total 0 q with pos|neg
    · exact ⟨n,by rw [abs_of_nonneg pos]⟩
    exact ⟨-n,by rw [abs_of_nonpos neg,Complex.ofReal_neg,Int.cast_neg,neg_mul,mul_neg]⟩
  have step := d.int_step m j
  rw [v,r,e] at step
  have w := k _ (band_translate m j p) (by rw [step]; simp) (by rw [step]; simpa using h)
  simpa [Complex.mul_im] using w

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
