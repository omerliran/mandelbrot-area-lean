module

public import MandelbrotArea.SurgeryCircuitRatioPolar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Comparison of disk integrals using circle averages
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace CircuitRatio
open Real (circleAverage)
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
public theorem disk (c : ℂ) (R : ℝ) (h : Continuous U) :
    (∫ z in ball c R, U z) =
      ∫ r in Ioo (0:ℝ) R, r * (2*π*circleAverage U c r) := by
  let W := fun z : ℂ ↦ U (c+z)
  have e : (fun z ↦ (ball c R).indicator U (c+z)) = (ball 0 R).indicator W := by
    ext x
    simp only [W,indicator,mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero]
  rw [← integral_indicator measurableSet_ball,← integral_add_left_eq_self _ c,e,
    integral_indicator measurableSet_ball,polar_zero R (show Continuous W by unfold W; fun_prop)]
  simp only [W,Real.circleAverage,circleMap,zero_add]

public lemma radial_int (c : ℂ) (R : ℝ) (h : Continuous U) :
    IntegrableOn (fun r ↦ r * (2*π*circleAverage U c r)) (Ioo 0 R) := by
  have w : Continuous (circleAverage U c) := Real.Continuous.circleAverage h
  exact ((continuous_id.mul (continuous_const.mul w)).continuousOn.integrableOn_compact
    isCompact_Icc).mono_set Ioo_subset_Icc_self

public theorem disk_mono (h : Continuous U) (g : Continuous V₀)
    (q : ∀ t, 0 < t → t < R → circleAverage U c t ≤ circleAverage V₀ c t) :
    (∫ z in ball c R, U z) ≤ ∫ z in ball c R, V₀ z := by
  rw [disk c R h,disk c R g]
  apply setIntegral_mono_on (radial_int c R h) (radial_int c R g) measurableSet_Ioo
  intro t v
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (q t v.1 v.2) (by positivity)) v.1.le
end CircuitRatio

end
end MandelbrotArea.Periods.Surgery
