module

public import MandelbrotArea.RadialSumLogInvertedChannel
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
# Rational summation of the varied critical trace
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

@[expose] public def line (a z : ℂ) := (1-a*z)⁻¹

public lemma analytic_line (a : ℂ) : AnalyticAt ℂ (line a) 0 :=
  (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)).fun_inv (by norm_num)

public lemma line_coeff (a : ℂ) (n : ℕ) : coeff (line a) n = a^n := by
  have b : AnalyticAt ℂ (fun z : ℂ ↦ (1-z)⁻¹) 0 :=
    (analyticAt_const.fun_sub analyticAt_id).fun_inv (by norm_num)
  have e := Reversion.binomial 0 n
  simp only [pow_one,Nat.zero_add,Nat.choose_self,Nat.cast_one] at e
  unfold line
  rw [Diagonal.dilate b a,e,mul_one]

@[expose] public def linearPart (z : ℂ) := 1/2 + z * (-1/4 * line (3/2) z)

public lemma analytic_linear : AnalyticAt ℂ linearPart 0 :=
  analyticAt_const.fun_add ((show AnalyticAt ℂ (fun z : ℂ ↦ z) 0 from analyticAt_id).fun_mul (analyticAt_const.fun_mul (analytic_line _)))

public lemma linear_coeff (n : ℕ) :
    coeff linearPart n =
      if n+1 = 1 then 1/2 else -1/4*(3/2:ℂ)^(n+1-2) := by
  cases n with
  | zero => rw [Reversion.zero,linearPart,zero_mul,add_zero,ite_eq_left rfl]
  | succ n =>
    unfold linearPart
    have h := (analyticAt_const (v:=(-1/4:ℂ))).fun_mul (analytic_line (3/2))
    rw [coeff_add analyticAt_const ((show AnalyticAt ℂ (fun z : ℂ ↦ z) 0 from analyticAt_id).fun_mul h),Gap.const_coeff,zero_add,
      Reversion.shift h,Reversion.scale (analytic_line _),line_coeff,ite_eq_right (by omega),
      show n+1+1-2=n by omega]

@[expose] public def response (z : ℂ) := line 2 z + (-1)*line (3/2) z + z * linearPart z

public lemma response_analytic : AnalyticAt ℂ response 0 :=
  ((analytic_line 2).fun_add (analyticAt_const.fun_mul (analytic_line _))).fun_add
    ((show AnalyticAt ℂ (fun z : ℂ ↦ z) 0 from analyticAt_id).fun_mul analytic_linear)

public theorem response_coeff (n : ℕ) : coeff response (n+1) = correction (n+1) := by
  have b := (analyticAt_const (v:=(-1:ℂ))).fun_mul (analytic_line (3/2))
  unfold response
  rw [coeff_add ((analytic_line 2).fun_add b) ((show AnalyticAt ℂ (fun z : ℂ ↦ z) 0 from analyticAt_id).fun_mul analytic_linear),
    coeff_add (analytic_line 2) b,Reversion.scale (analytic_line _),line_coeff,line_coeff,
    Reversion.shift analytic_linear,linear_coeff,correction,neg_one_mul,sub_eq_add_neg]

public theorem response_eq (a : 1-2*z ≠ 0) (b : 1-3/2*z ≠ 0) :
    response z = z*(1-2*z+2*z^2)/((1-2*z)*(1-3/2*z)) := by
  let A := 1-2*z
  let B := 1-3/2*z
  have e := mul_inv_cancel₀ a
  have d := mul_inv_cancel₀ b
  rw [response,linearPart,line,line,eq_div_iff (mul_ne_zero a b)]
  linear_combination B*e - (1+z^2/4)*A*d

@[expose] public def value (z : ℂ) := 2*corePower 2 z + (-1) + (-1)*response z

public lemma value_analytic : AnalyticAt ℂ value 0 :=
  ((analyticAt_const.fun_mul (core_power_analytic _)).fun_add analyticAt_const).fun_add
    (analyticAt_const.fun_mul response_analytic)

public theorem value_coeff (n : ℕ) : total 0 n = coeff value n := by
  cases n with
  | zero =>
    rw [Reversion.zero]
    norm_num [value,total,response,line,corePower,Post.primitive,core_zero]
  | succ n =>
    unfold value
    have b := (analyticAt_const (v:=(2:ℂ))).fun_mul (core_power_analytic 2)
    have a := analyticAt_const (v:=(-1:ℂ)) (x:=(0:ℂ)) (𝕜:=ℂ)
    rw [coeff_add (b.fun_add a) (a.fun_mul response_analytic),coeff_add b a,
      Reversion.scale (core_power_analytic _),Reversion.scale response_analytic,
      Gap.const_coeff,add_zero,response_coeff,first_channel,neg_one_mul,sub_eq_add_neg]

end Post.Inverted

end LogMean

end
end MandelbrotArea.Periods.RadialSum
