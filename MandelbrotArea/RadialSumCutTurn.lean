module

public import MandelbrotArea.RadialSumCutPotential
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
# The univalent winding calculation by Cauchy's formula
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

@[expose] public def tangent (g : ℂ → ℂ) (z : ℂ) := z*deriv g z

@[expose] public def turn (g : ℂ → ℂ) (c : ℂ) :=
  circleAverage (fun z ↦ trace (tangent g) g z c) 0 1

public lemma tangent_analytic (e : AnalyticOnNhd ℂ g (closedBall 0 1)) :
    AnalyticOnNhd ℂ (tangent g) (closedBall 0 1) :=
  fun z h ↦ analyticAt_id.fun_mul (e z h).deriv

public lemma closed_ne (h : c ∉ g '' Metric.sphere 0 1)
    (e : c ∉ g '' ball 0 1) (l : z ∈ closedBall (0:ℂ) 1) : g z ≠ c := by
  intro y
  rcases (mem_closedBall_zero_iff.mp l).eq_or_lt with a|a
  · exact h ⟨z,mem_sphere_zero_iff_norm.mpr a,y⟩
  exact e ⟨z,mem_ball_zero_iff.mpr a,y⟩

public theorem turn_outside (e : AnalyticOnNhd ℂ g (closedBall 0 1))
    (h : c ∉ g '' Metric.sphere 0 1) (l : c ∉ g '' ball 0 1) :
    turn g c = 0 := by
  have b : AnalyticOnNhd ℂ (fun w ↦ trace (tangent g) g w c) (closedBall 0 1) :=
    fun w d ↦ (tangent_analytic e w d).fun_mul
      (((e w d).fun_sub analyticAt_const).fun_inv (sub_ne_zero.mpr (closed_ne h l d)))
  have y := b.differentiableOn.diffContOnCl_ball (R:=|(1:ℝ)|) (by rw [abs_one])
  rw [turn,y.circleAverage,trace,tangent,zero_mul,zero_mul]

public lemma slope_ne (e : AnalyticOnNhd ℂ g (closedBall 0 1))
    (i : InjOn g (ball 0 1)) (u : w ∈ ball (0:ℂ) 1)
    (h : g w ∉ g '' Metric.sphere 0 1) (l : z ∈ closedBall (0:ℂ) 1) :
    dslope g w z ≠ 0 := by
  by_cases b : z=w
  · rw [b,dslope_same]
    exact i.deriv_ne_zero isOpen_ball u (e _ (ball_subset_closedBall u))
  rw [dslope_of_ne _ b,slope_def_field]
  refine div_ne_zero (sub_ne_zero.mpr fun d ↦ ?_) (sub_ne_zero.mpr b)
  rcases (mem_closedBall_zero_iff.mp l).eq_or_lt with a|a
  · exact h ⟨z,mem_sphere_zero_iff_norm.mpr a,d⟩
  exact b (i (mem_ball_zero_iff.mpr a) u d)

public theorem turn_inside (e : AnalyticOnNhd ℂ g (closedBall 0 1))
    (i : InjOn g (ball 0 1)) (u : w ∈ ball (0:ℂ) 1)
    (h : g w ∉ g '' Metric.sphere 0 1) : turn g (g w) = 1 := by
  let H := fun z ↦ deriv g z / dslope g w z
  have a : AnalyticOnNhd ℂ H (closedBall 0 1) :=
    fun z l ↦ (e z l).deriv.fun_div (e z l).dslope (slope_ne e i u h l)
  have y := a.differentiableOn.diffContOnCl_ball (R:=|(1:ℝ)|) (by rw [abs_one])
  have r := y.circleAverage_smul_div (show w ∈ ball (0:ℂ) |(1:ℝ)| by rwa [abs_one])
  have d : H w = 1 := by
    unfold H
    rw [dslope_same,
      div_self (i.deriv_ne_zero isOpen_ball u (e _ (ball_subset_closedBall u)))]
  rw [d] at r
  refine Eq.trans (Real.circleAverage_congr_sphere ?_) r
  intro z m
  rw [abs_one] at m
  have b : z ≠ w := fun p ↦ (mem_ball_zero_iff.mp u).ne
    (p ▸ mem_sphere_zero_iff_norm.mp m)
  have j : g z ≠ g w := fun p ↦ h ⟨z,m,p⟩
  have l := sub_ne_zero.mpr b
  have k := sub_ne_zero.mpr j
  simp only [trace,tangent,smul_eq_mul,H,dslope_of_ne g b,slope_def_field,sub_zero]
  field_simp

public lemma boundary_null (e : AnalyticOnNhd ℂ g (closedBall 0 1)) :
    volume (g '' Metric.sphere 0 1) = 0 := by
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume ?_ (volume.addHaar_sphere _ _)
  exact fun z h ↦ ((e z (Metric.sphere_subset_closedBall h)).differentiableAt.restrictScalars
    ℝ).differentiableWithinAt

public theorem turn_ae (e : AnalyticOnNhd ℂ g (closedBall 0 1))
    (i : InjOn g (ball 0 1)) :
    turn g =ᵐ[volume] (g '' ball 0 1).indicator (fun _ ↦ (1:ℂ)) := by
  have d : ∀ᵐ c : ℂ, c ∉ g '' Metric.sphere 0 1 := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using boundary_null e
  filter_upwards [d] with c h
  by_cases l : c ∈ g '' ball 0 1
  · rw [indicator_of_mem l]
    obtain ⟨w,u,rfl⟩ := l
    exact turn_inside e i u h
  rw [turn_outside e h l,indicator_of_notMem l]

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
