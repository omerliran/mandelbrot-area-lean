module

public import MandelbrotArea.SweepRadialBasic

/-!
# Positive radial contractions of nonzero chart inputs
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {y : ℂ} {r : ℝ}

public theorem spoke_input (a : r ∈ Ioc (0 : ℝ) 1)
    (q : y ∈ ball (0 : ℂ) 1) (n : y ≠ 0) :
    (r : ℂ) * y ∈ disk ∧ (r : ℂ) * y ≠ 0 := by
  refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.mpr a.1.ne') n⟩
  rw [disk, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg a.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) a.2).trans_lt (mem_ball_zero_iff.mp q)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
