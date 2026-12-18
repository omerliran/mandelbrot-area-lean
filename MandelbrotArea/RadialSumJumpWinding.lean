module

public import MandelbrotArea.RadialSumForwardLimit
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

/-!
# An exactly evaluable positive-axis weighting from logarithmic derivatives
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Jump

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ}

@[expose] public def marked (w : ℂ) := axis w * w⁻¹

@[expose] public def order (U : ↑components) : ℂ := if period U = 1 then 1 else 0

@[expose] public def differential (U : ↑components) (w : ℂ) :=
  (π:ℂ) * (order U + w * deriv (Rotation.base U 1) w / Rotation.base U 1 w)

public lemma germ (U : ↑components) (e : ‖w‖ ≤ 1) (b : period U = 1) :
    extended U =ᶠ[𝓝 w] fun z ↦ z * Rotation.base U 1 z := by
  rcases e.eq_or_lt with u|u
  · filter_upwards [cardioid b u] with z l
    rw [l,Rotation.base,ite_eq_left b,Interior.parameter]
    ring
  filter_upwards [isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr u)] with z l
  simpa only [one_mul,ite_eq_left b] using base_value U (norm_one (α:=ℂ))
    (mem_ball_zero_iff.mp l).le

public lemma rate (U : ↑components) (e : Inside w) :
    differential U w = (π:ℂ) * w * deriv (extended U) w * (extended U w)⁻¹ := by
  have b := base_ne U (norm_one (α:=ℂ)) e.2
  have l := e.1
  rw [differential,order]
  split
  next y =>
    have d := germ U e.2 y
    rw [d.deriv_eq,d.self_of_nhds,
      ((hasDerivAt_id' w).fun_mul (base_analytic U norm_one e.2).differentiableAt.hasDerivAt).deriv]
    field_simp
  next y =>
    have a : Rotation.base U 1 = extended U := funext fun _ ↦ by simp [Rotation.base,y]
    rw [a,zero_add,div_eq_mul_inv]
    ring

public lemma analytic (U : ↑components) (e : ‖w‖ ≤ 1) :
    AnalyticAt ℂ (differential U) w := by
  have y := base_analytic U (norm_one (α:=ℂ)) e
  exact analyticAt_const.fun_mul (analyticAt_const.fun_add
    ((analyticAt_id.fun_mul y.deriv).fun_div y (base_ne U norm_one e)))

public lemma inside_analytic (U : ↑components) (t : Inside a) :
    AnalyticOnNhd ℂ (fun w ↦ differential U (a*w)) (closedBall 0 1) :=
  fun _ e ↦ (analytic U (t.bound (mem_closedBall_zero_iff.mp e))).comp
    (analyticAt_const.fun_mul analyticAt_id)

public theorem winding (U : ↑components) (t : Inside a) :
    circleAverage (fun w ↦ differential U (a*w)) 0 1 = (π:ℂ)*order U := by
  have y := (inside_analytic U t).differentiableOn.diffContOnCl_ball
    (R:=|(1:ℝ)|) (by rw [abs_one])
  simpa only [mul_zero,differential,zero_mul,zero_div,add_zero] using y.circleAverage

public lemma diagonal_marked (U : ↑components) (t : Inside a) :
    particle marked a U (extended U a) = differential U a := by
  have b := (map_ne_zero (starRingEnd ℂ)).mpr (Deform.point_ne U t)
  rw [rate U t,particle,marked,axis,ite_eq_left (Deform.diagonal U t),one_mul,mul_inv]
  field_simp

end TracePair.Jump

end
end MandelbrotArea.Periods.RadialSum
