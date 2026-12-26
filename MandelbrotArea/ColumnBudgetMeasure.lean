module

public import MandelbrotArea.ColumnBudgetBasic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurability and hyperbolic area of injective strip images
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {U : Set ℂ}

public theorem Side.image_meas (X : Side S) (m : MeasurableSet U) (b : U ⊆ band 1)
    (j : InjOn X.chart U) : MeasurableSet (X.chart '' U) :=
  m.image_of_continuousOn_injOn (X.reg.continuousOn.mono b) j

public theorem Side.mass_eq (X : Side S) (m : MeasurableSet U) (b : U ⊆ band 1)
    (j : InjOn X.chart U) :
    S.mass (X.chart '' U) = ∫ z in U, bandDensity z ^ 2 := by
  rw [Layout.mass,integral_holomorphic_image m (fun z i ↦ (X.reg z (b i)).differentiableAt) j]
  apply setIntegral_congr_fun m
  intro z i
  simp only [smul_eq_mul]
  rw [mul_comm,← mul_pow,X.metric (b i)]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
