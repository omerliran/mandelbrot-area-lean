module

public import MandelbrotArea.RadialSumLogInvertedSum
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
# A rational sum for the changes of all reciprocal centers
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

namespace Post.Inverted

public theorem analytic (m : ℕ) : AnalyticOnNhd ℂ (whole m) zone := by
  have e := Complex.differentiableOn_tsum_of_summable_norm
    (F:=fun t : ↑components × ℕ ↦ fun z ↦ term m z t.1 t.2)
    (double m radius).norm (fun _ ↦ by unfold term; fun_prop) zone_open (by
      intro t z b
      change ‖term m z t.1 t.2‖ ≤ ‖term m boundary t.1 t.2‖
      rw [term,term,norm_mul,norm_mul,norm_pow,norm_pow,boundary_norm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (small_norm b).le _)
        (norm_nonneg _))
  have t (z : ℂ) (b : z ∈ zone) : whole m z = ∑' i, uncurry (term m z) i := by
    rw [(double m (convergence b)).tsum_prod]
    exact tsum_congr fun U ↦ (local_sum m U b).tsum_eq.symm
  exact (e.congr t).analyticOnNhd zone_open

public theorem local_value : whole 0 =ᶠ[𝓝 0] value := by
  filter_upwards [local_expansion value_analytic,zone_open.eventually_mem inside_zero] with z a b
  have e := by_degree 0 b
  simp only [value_coeff] at e
  exact e.unique a

public lemma ne_two (b : z ∈ zone) : 1-2*z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have d := congrArg norm h
  norm_num [norm_mul] at d
  linarith [small_norm b]

public lemma on_zone : AnalyticOnNhd ℂ response zone := by
  intro z b
  have a : AnalyticAt ℂ (line 2) z :=
    (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)).fun_inv (ne_two b)
  have d : AnalyticAt ℂ (line (3/2)) z :=
    (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)).fun_inv (shift_ne b)
  exact (a.fun_add (analyticAt_const.fun_mul d)).fun_add
    (analyticAt_id.fun_mul (analyticAt_const.fun_add
      (analyticAt_id.fun_mul (analyticAt_const.fun_mul d))))

public theorem rational (a : ‖w‖ < 1/40) :
    whole 0 (parameter w) = (1-w)⁻¹^2 - 1 - response (parameter w) := by
  let D := ball (0:ℂ) (1/40)
  have h : AnalyticOnNhd ℂ (fun v ↦ whole 0 (parameter v)) D :=
    fun _ b ↦ (analytic _ _ (mapped (mem_ball_zero_iff.mp b))).comp (param_analytic _)
  have d : AnalyticOnNhd ℂ (fun v ↦ (1-v)⁻¹^2 - 1 - response (parameter v)) D := by
    intro v b
    have q : 1-v ≠ 0 := sub_ne_zero.mpr fun e ↦ by
      have l := mem_ball_zero_iff.mp b
      rw [← e,norm_one] at l
      norm_num at l
    exact ((((analyticAt_const.fun_sub analyticAt_id).fun_inv q).fun_pow _).fun_sub
      analyticAt_const).fun_sub ((on_zone _ (mapped (mem_ball_zero_iff.mp b))).comp (param_analytic _))
  apply h.eqOn_of_preconnected_of_eventuallyEq d (convex_ball _ _).isPreconnected
    (mem_ball_self (by norm_num)) _ (mem_ball_zero_iff.mpr a)
  have l := (param_analytic 0).continuousAt.tendsto
  rw [param_zero] at l
  filter_upwards [l.eventually local_value,reversed.left] with v e t
  rw [e,value,corePower,Post.primitive,ite_eq_right (by decide : (2:ℕ) ≠ 0),core,parameter,t]
  push_cast
  ring

public theorem all_reciprocals (a : ‖w‖ < 1/40) :
    HasSum (fun U : ↑components ↦ (central U).val⁻¹ - (moved U (parameter w))⁻¹)
      ((1-w)⁻¹^2 - 1 - parameter w*(1-2*parameter w+2*(parameter w)^2) /
        ((1-2*parameter w)*(1-3/2*parameter w))) := by
  rw [← response_eq (ne_two (mapped a)) (shift_ne (mapped a)),← rational a]
  refine (absolute 0 (mapped a)).congr_fun fun U ↦ ?_
  simp only [move,primitive,Nat.cast_zero,zero_add,pow_one,div_one]
  ring

end Post.Inverted

end LogMean

end
end MandelbrotArea.Periods.RadialSum
