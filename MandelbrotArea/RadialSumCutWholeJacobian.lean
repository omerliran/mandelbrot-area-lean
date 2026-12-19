module

public import MandelbrotArea.RadialSumCutTubeRegions
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Count
import Ray.Misc.Complex

/-!
# A product measure on the multiplier disk with exactly summable Jacobian weights
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

namespace Whole

open Tube (Data Recovers)
variable {l h : ℝ}

@[expose] public def domain := ball (0:ℂ) 1
@[expose] public def unitDisk := (volume : Measure ℂ).restrict domain

public instance : IsFiniteMeasure unitDisk := by
  constructor
  rw [unitDisk,Measure.restrict_apply_univ]
  exact measure_ball_lt_top

@[expose] public def value (U : ↑components) :=
  domain.indicator (extended U)

@[expose] public def slope (U : ↑components) :=
  domain.indicator (deriv (extended U))

public lemma domain_ae : ∀ᵐ w ∂unitDisk, w ∈ domain := ae_restrict_mem measurableSet_ball

public lemma continuous_value (U : ↑components) :
    ContinuousOn (extended U) (closedBall 0 1) :=
  fun _ e ↦ (at_circle _ (mem_closedBall_zero_iff.mp e)).continuousAt.continuousWithinAt

public lemma continuous_slope (U : ↑components) :
    ContinuousOn (deriv (extended U)) (closedBall 0 1) :=
  fun _ e ↦ (at_circle _ (mem_closedBall_zero_iff.mp e)).deriv.continuousAt.continuousWithinAt

public lemma measurable_value (U : ↑components) : Measurable (value U) := by
  classical
  exact ((continuous_value U).mono ball_subset_closedBall).measurable_piecewise
    continuousOn_const measurableSet_ball

public lemma measurable_slope (U : ↑components) : Measurable (slope U) := by
  classical
  exact ((continuous_slope U).mono ball_subset_closedBall).measurable_piecewise
    continuousOn_const measurableSet_ball

public lemma value_bound (U : ↑components) (w : ℂ) : ‖value U w‖ ≤ 2 := by
  by_cases e : w ∈ domain
  · rw [value,Set.indicator_of_mem e]
    exact Exterior.chart_bound U (mem_ball_zero_iff.mp e).le
  rw [value,Set.indicator_of_notMem e,norm_zero]
  norm_num

public lemma slope_bound (U : ↑components) : ∃ K : ℝ, ∀ w, ‖slope U w‖ ≤ K := by
  obtain ⟨K,d⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn (continuous_slope U)
  refine ⟨max 0 K,fun w ↦ ?_⟩
  by_cases e : w ∈ domain
  · rw [slope,Set.indicator_of_mem e]
    exact (d w (ball_subset_closedBall e)).trans (le_max_right _ _)
  rw [slope,Set.indicator_of_notMem e,norm_zero]
  exact le_max_left _ _

public lemma sq_integrable (U : ↑components) :
    Integrable (fun z ↦ ‖slope U z‖^2) unitDisk := by
  obtain ⟨K,d⟩ := slope_bound U
  refine Integrable.of_bound (((measurable_slope U).norm.pow_const 2).aestronglyMeasurable)
    (K^2) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (d z) _

public theorem jacobian (U : ↑components) (S : Set ℂ) (m : MeasurableSet S) :
    (∫ z, ‖slope U z‖^2 * S.indicator (fun _ ↦ (1:ℝ)) (value U z) ∂unitDisk) =
      volume.real (U.val ∩ S) := by
  have y : chart U 1 = extended U := funext fun z ↦ by rw [chart,one_mul]
  have i : InjOn (extended U) domain := by rw [←y];exact injective U Deform.one
  have b : extended U '' domain = U.val := by rw [←y];exact domain_one U
  have h (z : ℂ) (e : z ∈ domain) := (at_circle U (mem_ball_zero_iff.mp e).le).differentiableAt
  have d (z : ℂ) (e : z ∈ domain) :
      HasFDerivWithinAt (extended U) (fderiv ℝ (extended U) z) domain z :=
    ((h z e).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have y := integral_image_eq_integral_abs_det_fderiv_smul volume
    (show MeasurableSet domain from measurableSet_ball) d i (S.indicator (fun _ ↦ (1:ℝ)))
  rw [b,setIntegral_indicator m,setIntegral_const,smul_eq_mul,mul_one] at y
  rw [y]
  refine integral_congr_ae ?_
  filter_upwards [domain_ae] with z l
  rw [Complex.fderiv_det (h z l),abs_sq,smul_eq_mul,slope,value,
    Set.indicator_of_mem l,Set.indicator_of_mem l]

public theorem energy (U : ↑components) :
    (∫ z, ‖slope U z‖^2 ∂unitDisk) = volume.real U.val := by
  simpa using jacobian U Set.univ MeasurableSet.univ

end Whole

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
