module

public import MandelbrotArea.RailJacobianBasic

/-!
# Real derivative of the two rail coordinates
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {f : ℂ → ℂ} {z : ℂ}

public theorem railCoordinates_deriv (d : DifferentiableAt ℂ f z) :
    DifferentiableAt ℝ (railCoordinates f) z ∧
      ∀ w, fderiv ℝ (railCoordinates f) z w = xy (w.re,(w * deriv f z).re) := by
  have second := Complex.reCLM.hasFDerivAt.comp z (d.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have pair := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
    (Complex.reCLM.hasFDerivAt.prodMk second)
  unfold railCoordinates
  rw [xy_eq]
  exact ⟨pair.differentiableAt, fun w ↦ congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L w) pair.fderiv⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
