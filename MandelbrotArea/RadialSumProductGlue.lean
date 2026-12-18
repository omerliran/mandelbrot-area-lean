module

public import MandelbrotArea.RadialSumProductCollision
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Detecting positive real product poles on the entire multiplier circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Product

open Susceptibility
open Lauricella (K)

open Real (circleAverage)

public lemma reflected (b : AnalyticOnNhd ℂ g (closedBall 0 1)) (t : ‖w‖ < 1) :
    circleAverage (fun z : ℂ ↦ (1-w*z)⁻¹ * g z) 0 1 = g 0 := by
  have h : AnalyticOnNhd ℂ (fun z : ℂ ↦ (1-w*z)⁻¹ * g z) (closedBall 0 1) := by
    intro z l
    have d : (1:ℂ) - w*z ≠ 0 := by
      have v : ‖w*z‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp l)).trans_lt t
      exact sub_ne_zero.mpr fun e ↦ by rw [← e,norm_one] at v; exact v.false
    exact ((analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)).fun_inv d).fun_mul
      (b z l)
  have y := h.differentiableOn.diffContOnCl_ball (R:=|(1:ℝ)|) (by rw [abs_one])
  simpa only [mul_zero,sub_zero,inv_one,one_mul] using y.circleAverage

public theorem glue (a : AnalyticOnNhd ℂ f (closedBall 0 1))
    (b : AnalyticOnNhd ℂ g (closedBall 0 1))
    (h : EqOn f (fun z ↦ g z⁻¹) (Metric.sphere 0 1)) (l : ‖w‖ ≤ 1) :
    f w = g 0 := by
  have t : EqOn f (fun _ ↦ g 0) (ball (0:ℂ) 1) := by
    intro u v
    have d := a.differentiableOn.diffContOnCl_ball (R:=|(1:ℝ)|) (by rw [abs_one])
    rw [← d.circleAverage_smul_div (by rwa [abs_one] : u ∈ ball (0:ℂ) |(1:ℝ)|),
      ← Real.circleAverage_zero_one_congr_inv]
    refine (Real.circleAverage_congr_sphere ?_).trans (reflected b (mem_ball_zero_iff.mp v))
    intro z m
    have j : ‖z‖ = 1 := by simpa using m
    have r : z ≠ 0 := by rintro rfl; simp at j
    have e : f z⁻¹ = g z := by
      rw [h (by rw [mem_sphere_zero_iff_norm,norm_inv,j,inv_one] : z⁻¹ ∈ Metric.sphere 0 1)]
      simp
    dsimp only
    rw [e,smul_eq_mul,sub_zero]
    congr 1
    rw [show z⁻¹-u = (1-u*z)/z by field_simp,div_eq_mul_inv,inv_div,div_eq_mul_inv,
      ← mul_assoc,inv_mul_cancel₀ r,one_mul]
  have e := mem_closedBall_zero_iff.mpr l
  have u := (a w e).continuousAt
  rw [← closure_ball _ one_ne_zero] at e
  by_contra d
  obtain ⟨z,h,k⟩ := ((mem_closure_iff_frequently.mp e).and_eventually
    (u.eventually_ne d)).exists
  exact k (t h)

public theorem alternative (a : AnalyticOnNhd ℂ f (closedBall 0 1))
    (b : AnalyticOnNhd ℂ g (closedBall 0 1)) :
    (∀ z : ℂ, ‖z‖ ≤ 1 → f z = g 0) ∨
    ∀ᶠ z in codiscreteWithin (Metric.sphere (0:ℂ) 1), f z ≠ g z⁻¹ := by
  have c : AnalyticOnNhd ℂ (fun z ↦ g z⁻¹) (Metric.sphere (0:ℂ) 1) := by
    intro z h
    have u := mem_sphere_zero_iff_norm.mp h
    have e : z ≠ 0 := by rintro rfl; simp at u
    have j : z⁻¹ ∈ closedBall (0:ℂ) 1 := by
      rw [mem_closedBall_zero_iff,norm_inv,u,inv_one]
    exact (b z⁻¹ j).comp (analyticAt_inv e)
  exact ((a.mono sphere_subset_closedBall).eqOn_or_eventually_ne_of_preconnected
    c (isPreconnected_sphere (by simp) _ _)).imp_left fun h _ d ↦ glue a b h d

end TracePair.Product

end
end MandelbrotArea.Periods.RadialSum
