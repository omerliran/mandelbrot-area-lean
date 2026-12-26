module

public import MandelbrotArea.PaidArcBasic

/-!
# Preserving the strip weight at a translated coordinate
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {F : ℂ → ℂ} {k : ℤ} {r : ℝ} {z : ℂ}

public theorem shiftedInverse_weight (d : StripMap (shiftedInverse F k r)) (e : z ∈ band 1) :
    stripWeight F z = stripWeight (shiftedInverse F k r) (z + (k:ℂ)*(r:ℂ)) := by
  have shift : (((k:ℝ)*r : ℝ) : ℂ) = (k:ℂ)*(r:ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [← shift]
  refine stripWeight_shift e d ?_
  intro y _
  rw [shift, shiftedInverse_cancel]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
