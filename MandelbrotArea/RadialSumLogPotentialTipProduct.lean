module

public import MandelbrotArea.RadialSumLogPotentialFull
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Rational product at the critical parameter minus two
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

namespace Post.Potential

public lemma norm_tip : 2 ≤ ‖(-2:ℂ)‖ := by norm_num

public theorem local_tip : logarithm (-2) =ᶠ[𝓝 0] tipLog := by
  filter_upwards [local_expansion tip_analytic,
    ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/64)] with w a b
  have t := parallel legal_tip norm_tip (mem_ball_zero_iff.mp b)
  simp only [tip_coeff] at t
  exact t.unique a

public theorem tip_link (b : w ∈ window) :
    Complex.exp (logarithm (-2) w) * ((1+w/2)*(1-w/4)) = 1+(aggregate 1 w+w/2)/2 := by
  have l : AnalyticOnNhd ℂ (fun w ↦ Complex.exp (logarithm (-2) w) *
      ((1+w/2)*(1-w/4))) window :=
    fun _ a ↦ (analytic legal_tip norm_tip _ a).cexp.fun_mul
      ((analyticAt_const.fun_add (analyticAt_id.fun_div analyticAt_const (by norm_num))).fun_mul
        (analyticAt_const.fun_sub (analyticAt_id.fun_div analyticAt_const (by norm_num))))
  have r : AnalyticOnNhd ℂ (fun w ↦ 1+(aggregate 1 w+w/2)/2) window :=
    fun _ a ↦ analyticAt_const.fun_add
      (((aggregate_analytic (le_refl 1) _ (subset a)).fun_add
        (analyticAt_id.fun_div analyticAt_const (by norm_num))).fun_div analyticAt_const (by norm_num))
  apply l.eqOn_of_preconnected_of_eventuallyEq r (convex_ball _ _).isPreconnected
    (mem_ball_self (by norm_num)) _ b
  have e (a : ℂ) : ∀ᶠ w in 𝓝 (0:ℂ), 1-a*w ≠ 0 := by
    have t : ContinuousAt (fun w : ℂ ↦ 1-a*w) 0 := by fun_prop
    exact t.eventually_ne (by norm_num)
  have d : ContinuousAt (fun w ↦ (-2-source w)/(-2-0)) (0:ℂ) :=
    ((continuousAt_const.sub source_analytic.continuousAt).div_const _)
  filter_upwards [local_tip,displacement_local,e (-1/2),e (1/4),
    d.eventually_ne (y:=0) (by rw [source_zero]; norm_num)] with v h s t q k
  rw [h,s,tipLog,potential,shift,logLine,logLine,neg_one_mul,neg_one_mul,
    Complex.exp_add,Complex.exp_add,Complex.exp_log k,Complex.exp_neg,Complex.exp_log t,
    Complex.exp_neg,Complex.exp_log q,show 1+v/2 = 1-(-1/2)*v by ring,
    show 1-v/4 = 1-1/4*v by ring,source,displaced]
  have cancel (A B C : ℂ) (u : B ≠ 0) (t : C ≠ 0) : A*B⁻¹*C⁻¹*(B*C) = A := by
    rw [mul_assoc A,← mul_inv,inv_mul_cancel_right₀ (mul_ne_zero u t)]
  rw [cancel _ _ _ t q]
  ring

public lemma tip_denom (b : w ∈ window) : (1+w/2)*(1-w/4) ≠ 0 := by
  have l := within b
  apply mul_ne_zero
  · intro e
    have t := congrArg norm (eq_neg_of_add_eq_zero_left e)
    norm_num [norm_div] at t
    linarith
  intro e
  have t := congrArg norm (sub_eq_zero.mp e)
  norm_num [norm_div] at t
  linarith

public theorem tip_product (b : w ∈ window) :
    HasProd (fun U ↦ relative (-2) U w)
      ((1+(aggregate 1 w+w/2)/2)/((1+w/2)*(1-w/4))) := by
  rw [← (eq_div_iff (tip_denom b)).mpr (tip_link b)]
  exact product legal_tip norm_tip (within b)

public lemma parameter_small (a : ‖w‖ < 1/300) : parameter w ∈ window := by
  rw [window,mem_ball_zero_iff,parameter,cubic,norm_mul,norm_mul,norm_pow,Complex.norm_ofNat]
  have q : ‖1-w‖ ≤ 301/300 := by
    have d := norm_sub_le (1:ℂ) w
    rw [norm_one] at d
    linarith
  apply lt_of_le_of_lt (mul_le_mul a.le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) q 2) (by norm_num)) (by positivity) (by norm_num))
  norm_num

public theorem all_tip_ratios (a : ‖w‖ < 1/300) :
    HasProd (fun U : ↑components ↦ (moved U (parameter w)+2)/((central U).val+2))
      ((1+w*(1-w)/2)/((1+parameter w/2)*(1-parameter w/4))) := by
  have t := tip_product (parameter_small a)
  rw [rational_sum (by linarith : ‖w‖ < 1/40),
    show w^2*(1-w) + parameter w/2 = w*(1-w) by rw [parameter,cubic]; ring] at t
  refine t.congr_fun fun U ↦ ?_
  rw [relative,show -2-moved U (parameter w) = -(moved U (parameter w)+2) by ring,
    show -2-(central U).val = -((central U).val+2) by ring,neg_div_neg_eq]

end Post.Potential

end LogMean

end
end MandelbrotArea.Periods.RadialSum
