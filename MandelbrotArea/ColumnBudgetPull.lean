module

public import MandelbrotArea.ColumnBudgetBasic
import Ray.Misc.Complex

/-!
# Integrability of the strip density above a patch of the core
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx : Type} {S : Layout Idx} {U : Set ℂ}

public theorem Side.integrable [Fintype Idx] (X : Side S) (m : MeasurableSet U)
    (b : U ⊆ band 1) (j : InjOn X.chart U) (c : X.chart '' U ⊆ S.core) :
    IntegrableOn (fun z => bandDensity z ^ 2) U := by
  have d (z : ℂ) (i : z ∈ U) : HasFDerivWithinAt X.chart (fderiv ℝ X.chart z) U z :=
    ((X.reg z (b i)).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have a := S.core_area.1.mono_set c
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume m d j] at a
  refine a.congr_fun ?_ m
  intro z i
  simp only [Complex.fderiv_det (X.reg z (b i)).differentiableAt, abs_sq, smul_eq_mul]
  rw [← X.metric (b i), mul_pow, mul_comm]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
