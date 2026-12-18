module

public import MandelbrotArea.RadialSumLogPostClosed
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
# Rational parametrization of both all-period formulas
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

@[expose] public def parameter (w : ℂ) := w*cubic w

public lemma param_analytic (w : ℂ) : AnalyticAt ℂ parameter w :=
  analyticAt_id.fun_mul (analyticAt_const.fun_mul
    ((analyticAt_const.fun_sub analyticAt_id).fun_pow _))

public lemma param_zero : parameter 0 = 0 := zero_mul _

public lemma mapped (a : ‖w‖ < 1/40) : parameter w ∈ zone := by
  rw [zone,mem_ball_zero_iff,parameter,cubic,norm_mul,norm_mul,norm_pow,Complex.norm_ofNat]
  have q : ‖1-w‖ ≤ 41/40 := by
    have d := norm_sub_le (1:ℂ) w
    rw [norm_one] at d
    linarith
  apply lt_of_le_of_lt (mul_le_mul a.le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) q 2) (by norm_num)) (by positivity) (by norm_num))
  norm_num

public theorem rational_sum (a : ‖w‖ < 1/40) :
    aggregate 1 (parameter w) = w^2*(1-w) := by
  let D := ball (0:ℂ) (1/40)
  have t : AnalyticOnNhd ℂ (fun v ↦ aggregate 1 (parameter v)) D :=
    fun _ h ↦ (aggregate_analytic (le_refl 1) _ (mapped (mem_ball_zero_iff.mp h))).comp
      (param_analytic _)
  have u : AnalyticOnNhd ℂ (fun v : ℂ ↦ v^2*(1-v)) D :=
    fun _ _ ↦ (analyticAt_id.fun_pow 2).fun_mul (analyticAt_const.fun_sub analyticAt_id)
  apply t.eqOn_of_preconnected_of_eventuallyEq u (convex_ball _ _).isPreconnected
    (mem_ball_self (by norm_num)) _ (mem_ball_zero_iff.mpr a)
  have h := (param_analytic 0).continuousAt.tendsto
  rw [param_zero] at h
  filter_upwards [h.eventually displacement_local,reversed.left,
    eventually_ne_nhds (by norm_num : (0:ℂ) ≠ 1)] with v d l k
  rw [d,displaced,core,parameter,l,cubic]
  have b := sub_ne_zero.mpr k.symm
  field_simp
  ring

public lemma shift_ne (h : z ∈ zone) : 1-3/2*z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro d
  have e := congrArg norm d
  norm_num [norm_mul,norm_div] at e
  linarith [small_norm h]

public theorem rational_product (a : ‖w‖ < 1/40) :
    Complex.exp (aggregate 0 (parameter w)) =
      (1-2*parameter w)/((1-3/2*parameter w)*(1-w)) := by
  have h := product_link (mapped a)
  rw [rational_sum a] at h
  by_cases y : w = 0
  · have d : aggregate 0 0 = 0 := logarithm_local.self_of_nhds.trans zero_log
    norm_num [y,param_zero,d]
  have t : 1-w ≠ 0 := sub_ne_zero.mpr (fun e ↦ by rw [← e,norm_one] at a; norm_num at a)
  have v := shift_ne (mapped a)
  rw [eq_div_iff (mul_ne_zero v t)]
  apply mul_left_cancel₀ (mul_ne_zero y t)
  rw [parameter,cubic] at h ⊢
  linear_combination h

public theorem all_displacements (a : ‖w‖ < 1/40) :
    HasSum (fun U : ↑components ↦ moved U (parameter w) - (central U).val) (w^2*(1-w)) :=
  rational_sum a ▸ sum_centers (mapped a)

public theorem all_ratios (a : ‖w‖ < 1/40) :
    HasProd (ratioTerm (parameter w))
      ((1-2*parameter w)/((1-3/2*parameter w)*(1-w))) :=
  rational_product a ▸ product_centers (mapped a)

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
