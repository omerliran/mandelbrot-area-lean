module

public import MandelbrotArea.LeafMassBasic
import MandelbrotArea.ColumnBudgetMeasure
import Ray.Misc.Complex

/-!
# Physical area on a passage rectangle

The chart is injective on the rectangle. Its real Jacobian is the
squared norm of its complex derivative throughout that rectangle.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {V : ℂ → ℝ}

public theorem Passage.area_pull (E : Passage S) (p : Integrable V) :
    IntegrableOn (areaPull E.start.chart V) E.rectangle ∧
      (∫ z in E.rectangle, areaPull E.start.chart V z) =
        ∫ y in E.start.chart '' E.rectangle, V y := by
  have a (z : ℂ) (i : z ∈ E.rectangle) : DifferentiableAt ℂ E.start.chart z :=
    (E.start.reg z i.1).differentiableAt
  have d (z : ℂ) (i : z ∈ E.rectangle) :
      HasFDerivWithinAt E.start.chart (fderiv ℝ E.start.chart z) E.rectangle z :=
    ((a z i).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  constructor
  · have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      E.rectangle_meas d E.rectangle_inj V).mp p.integrableOn
    refine h.congr_fun (fun z i ↦ ?_) E.rectangle_meas
    simp only [Complex.fderiv_det (a z i),abs_sq,smul_eq_mul,areaPull]
  · exact (integral_holomorphic_image E.rectangle_meas a E.rectangle_inj V).symm

public theorem Passage.image_meas (E : Passage S) :
    MeasurableSet (E.start.chart '' E.rectangle) :=
  E.start.image_meas E.rectangle_meas (fun _ i ↦ i.1) E.rectangle_inj

end MandelbrotArea.Periods.Renorm.Coverage.Surface
