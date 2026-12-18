module

public import MandelbrotArea.RadialSumCutTurn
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

/-!
# Disk areas of arbitrary multiplier subcharts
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

@[expose] public def density (g : ℂ → ℂ) (r : ℝ) (w : ℂ) :=
  tangent g w * potential r (g w)

public lemma image_measurable (e : AnalyticOnNhd ℂ g (closedBall 0 1))
    (i : InjOn g (ball 0 1)) : MeasurableSet (g '' ball 0 1) :=
  measurableSet_ball.image_of_continuousOn_injOn
    (e.continuousOn.mono ball_subset_closedBall) i

public theorem disk_area (h : 0 ≤ r) (e : AnalyticOnNhd ℂ g (closedBall 0 1))
    (i : InjOn g (ball 0 1)) :
    circleAverage (density g r) 0 1 =
      (volume.real (ball (0:ℂ) r ∩ g '' ball 0 1):ℂ) := by
  have a := Cut.swap r ((tangent_analytic e).continuousOn.mono Metric.sphere_subset_closedBall)
    (e.continuousOn.mono Metric.sphere_subset_closedBall)
  have y : ∀ w, (∫ c in ball 0 r, trace (tangent g) g w c) = density g r w := by
    intro w
    rw [density,←integral_potential h,←integral_const_mul]
    rfl
  simp only [y] at a
  rw [a,show (fun c ↦ circleAverage (fun z ↦ trace (tangent g) g z c) 0 1) = turn g from rfl,
    integral_congr_ae (ae_restrict_of_ae (turn_ae e i)),
    setIntegral_indicator (image_measurable e i),setIntegral_const,Complex.real_smul,mul_one]

@[expose] public def chart (U : ↑components) (a z : ℂ) := extended U (a*z)
@[expose] public def domain (U : ↑components) (a : ℂ) := chart U a '' ball 0 1
@[expose] public def sectionArea (U : ↑components) (a : ℂ) (r : ℝ) :=
  volume.real (ball (0:ℂ) r ∩ domain U a)

public lemma analytic (U : ↑components) (t : Inside a) :
    AnalyticOnNhd ℂ (chart U a) (closedBall 0 1) :=
  fun _ e ↦ (at_circle U (t.bound (mem_closedBall_zero_iff.mp e))).comp
    (analyticAt_const.fun_mul analyticAt_id)

public lemma smaller (t : Inside a) (e : z ∈ ball (0:ℂ) 1) : a*z ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.2).trans_lt (mem_ball_zero_iff.mp e)

public lemma injective (U : ↑components) (t : Inside a) : InjOn (chart U a) (ball 0 1) := by
  intro z e w d l
  rw [chart,chart,Arc.restrict _ (smaller t e),Arc.restrict _ (smaller t d)] at l
  exact mul_left_cancel₀ t.1 ((inverseBranch (central U)).injective (smaller t e) (smaller t d) l)

public lemma domain_measurable (U : ↑components) (t : Inside a) :
    MeasurableSet (domain U a) := image_measurable (analytic U t) (injective U t)

public lemma domain_eq (U : ↑components) (t : Inside a) :
    domain U a = Dirichlet.g U '' ball 0 ‖a‖ := by
  have d := norm_pos_iff.mpr t.1
  ext w
  constructor
  · rintro ⟨z,e,rfl⟩
    refine ⟨a*z,mem_ball_zero_iff.mpr ?_,(Arc.restrict U (smaller t e)).symm⟩
    rw [norm_mul]
    exact mul_lt_of_lt_one_right d (mem_ball_zero_iff.mp e)
  rintro ⟨z,e,rfl⟩
  refine ⟨z/a,mem_ball_zero_iff.mpr ?_,?_⟩
  · rw [norm_div,div_lt_one d];exact mem_ball_zero_iff.mp e
  rw [chart,mul_div_cancel₀ _ t.1,Arc.restrict _ (ball_subset_ball t.2 e)]

public lemma domain_sub (U : ↑components) (t : Inside a) :
    domain U a ⊆ U.val := by
  rw [domain_eq U t,←Dirichlet.image]
  exact image_mono (ball_subset_ball t.2)

public lemma domain_one (U : ↑components) : domain U 1 = U.val := by
  rw [domain_eq U Deform.one,norm_one,Dirichlet.image]

public theorem section_mean (U : ↑components) (t : Inside a) (h : 0 ≤ r) :
    circleAverage (density (chart U a) r) 0 1 = (sectionArea U a r:ℂ) :=
  disk_area h (analytic U t) (injective U t)

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
