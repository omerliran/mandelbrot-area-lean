module

public import MandelbrotArea.RadialSumLogPostImages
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
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# An algebraic sum and product over the full family of components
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

@[expose] public def ratioTerm (z : ℂ) (U : ↑components) :=
  if 1 < period U then moved U z / (central U).val else 1

public lemma central_value (U : ↑components) : extended U 0 = (central U).val := by
  rw [← (Tip.near_center U).eq_of_nhds,(inverseBranch _).center]

public theorem sum_centers (h : z ∈ zone) :
    HasSum (fun U : ↑components ↦ moved U z - (central U).val) (aggregate 1 z) := by
  refine (full (le_refl 1) (convergence h)).congr_fun fun U ↦ ?_
  rw [moved,central_value,add_sub_cancel_left]

public theorem product_centers (h : z ∈ zone) :
    HasProd (ratioTerm z) (Complex.exp (aggregate 0 z)) := by
  refine (full zero_le_one (convergence h)).cexp.congr_fun fun U ↦ ?_
  rw [comp_apply,ratioTerm]
  split_ifs with d
  · rw [chart_log d h,central_value]
  rw [missing d,Complex.exp_zero]

public theorem cubic_sum (h : z ∈ zone) :
    (aggregate 1 z + z/2)^3 = z/2 * aggregate 1 z := by
  have t := aggregate_analytic (le_refl 1)
  have a : AnalyticOnNhd ℂ (fun z ↦ (aggregate 1 z + z/2)^3) zone :=
    fun _ b ↦ ((t _ b).fun_add (analyticAt_id.fun_div analyticAt_const (by norm_num))).fun_pow _
  have b : AnalyticOnNhd ℂ (fun z ↦ z/2*aggregate 1 z) zone :=
    fun _ k ↦ (analyticAt_id.fun_div analyticAt_const (by norm_num)).fun_mul (t _ k)
  apply a.eqOn_of_preconnected_of_eventuallyEq b connected inside_zero _ h
  filter_upwards [displacement_local,displaced_equation] with v e q
  rw [e]
  exact sub_eq_zero.mp q

public theorem product_link (h : z ∈ zone) :
    z/2*(1-3/2*z)*Complex.exp (aggregate 0 z) =
      (aggregate 1 z + z/2)*(1-2*z) := by
  have l : AnalyticOnNhd ℂ (fun z ↦ z/2*(1-3/2*z)*Complex.exp (aggregate 0 z)) zone := by
    intro z b
    have t := (aggregate_analytic zero_le_one z b).cexp
    exact ((analyticAt_id.fun_div analyticAt_const (by norm_num)).fun_mul
      (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id))).fun_mul t
  have r : AnalyticOnNhd ℂ (fun z ↦ (aggregate 1 z + z/2)*(1-2*z)) zone :=
    fun z b ↦ ((aggregate_analytic (le_refl 1) z b).fun_add
      (analyticAt_id.fun_div analyticAt_const (by norm_num))).fun_mul
        (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id))
  apply l.eqOn_of_preconnected_of_eventuallyEq r connected inside_zero _ h
  have e (a : ℂ) : ∀ᶠ z in 𝓝 (0:ℂ), 1-a*z ≠ 0 := by
    have t : ContinuousAt (fun z : ℂ ↦ 1-a*z) 0 := by fun_prop
    exact t.eventually_ne (by norm_num)
  filter_upwards [displacement_local,logarithm_local,e 2,e (3/2),
    core_analytic.continuousAt.eventually_ne (show core 0 ≠ 0 by simp [core_zero])] with v a b u d k
  rw [a,b,logChange,corePower,primitive,ite_eq_left rfl,div_one,logLine,logLine,
    neg_one_mul,Complex.exp_add,Complex.exp_add,Complex.exp_log k,Complex.exp_log u,
    Complex.exp_neg,Complex.exp_log d,displaced]
  linear_combination v/2 * core v * (1-2*v) * mul_inv_cancel₀ d

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
