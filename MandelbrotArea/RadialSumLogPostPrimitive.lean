module

public import MandelbrotArea.RadialSumLogPostRevert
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
# Taylor coefficients for the regular and logarithmic deformations
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Post

open Gap

/-- The m-th normalized power. The order zero is logarithmic. -/
@[expose] public def primitive (m : ℕ) (a z : ℂ) :=
  if m = 0 then Complex.log (z/a) else z^m/m

@[expose] public def model (m : ℕ) (U : ↑components) (t : ℂ) :=
  primitive m (extended U 0) (deformed U t)
@[expose] public def standard (m : ℕ) (U : ↑components) (w : ℂ) :=
  primitive m (extended U 0) (extended U w)

public lemma slit (a : z ≠ 0) : z/z ∈ Complex.slitPlane := by
  rw [div_self a]
  exact Complex.one_mem_slitPlane

public lemma primitive_analytic (m : ℕ) (a : z ≠ 0) : AnalyticAt ℂ (primitive m z) z := by
  unfold primitive
  by_cases d : m = 0
  · simp only [d,ite_true]
    exact (analyticAt_id.fun_div analyticAt_const a).clog (slit a)
  simp only [ite_eq_right d]
  exact (analyticAt_id.fun_pow _).fun_div analyticAt_const (by exact_mod_cast d)

public lemma model_analytic (m : ℕ) (d : 1 < period U) : AnalyticAt ℂ (model m U) 0 :=
  (primitive_analytic m (chart_ne d (by simp : ‖(0:ℂ)‖ < 1))).comp_of_eq
    (deformed_analytic d) (deformed_zero d)

public lemma power_deriv (b : HasDerivAt f z w) (a : f w ≠ 0)
    (u : c ≠ 0) (v : f w / c ∈ Complex.slitPlane) (m : ℕ) :
    HasDerivAt (fun y ↦ primitive m c (f y)) (z * f w ^ m / f w) w := by
  unfold primitive
  cases m with
  | zero =>
    simp only [ite_true,pow_zero,mul_one]
    convert (b.div_const c).clog v using 1
    field_simp
  | succ m =>
    simp only [Nat.succ_ne_zero,ite_false]
    convert (b.fun_pow (m+1)).div_const ((m+1:ℕ):ℂ) using 1
    rw [Nat.add_sub_cancel,pow_succ]
    have t : ((m+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp

public lemma change_deriv (m j : ℕ) (d : 1 < period U)
    (e : period U * (k+1) = m+j+1) :
    (fun w ↦ deriv (standard m U) w * (density U w)⁻¹^(k+1)) =ᶠ[𝓝 0]
      fun w ↦ (-1:ℂ)^j * Test.rate (Gap.test j) U w := by
  have h := analyticChart U (by simp : ‖(0:ℂ)‖ < 1)
  have a := chart_ne d (by simp : ‖(0:ℂ)‖ < 1)
  have t := (h.fun_div analyticAt_const a).continuousAt.eventually
    (Complex.isOpen_slitPlane.eventually_mem (slit a))
  filter_upwards [t,h.eventually_analyticAt,h.continuousAt.eventually_ne a] with w u b r
  have v := power_deriv b.differentiableAt.hasDerivAt r a u m
  unfold standard
  rw [v.deriv,density,← inv_pow,← pow_mul,e,Test.rate,Gap.test,pole,zero_sub,
    inv_neg,neg_eq_neg_one_mul ((extended U w)⁻¹),mul_pow,
    pow_succ (-1:ℂ) (j+1),pow_succ (-1:ℂ) j]
  have s : ((-1:ℂ)^j)^2 = 1 := by
    rw [← pow_mul,mul_comm j,pow_mul,neg_one_sq,one_pow]
  simp only [pow_add,pow_one,inv_pow]
  field_simp
  linear_combination -(deriv (extended U) w) * s

public theorem model_coeff (d : 1 < period U) (e : period U*(k+1) = m+j+1) :
    coeff (model m U) (k+1) = (-1:ℂ)^j * Test.entry (Gap.test j) U k := by
  have a : (fun w ↦ model m U (w*density U w)) =ᶠ[𝓝 0] standard m U := by
    filter_upwards [substitution d] with w h
    rw [model,h,standard]
  have b := Reversion.invert (density_analytic U) (density_nonzero d) (model_analytic m d) a k
  have h := analyticChart U (by simp : ‖(0:ℂ)‖ < 1)
  have v : AnalyticAt ℂ (Test.rate (Gap.test j) U) 0 :=
    (((pole_analytic (chart_ne d (by simp : ‖(0:ℂ)‖ < 1)).symm).comp h).fun_pow _).fun_mul h.deriv
  rw [coeff_congr (change_deriv m j d e),Reversion.scale v] at b
  have p : (k+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [Test.entry,← mul_div_assoc,eq_div_iff p,mul_comm]
  exact b

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
