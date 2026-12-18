module

public import MandelbrotArea.RadialSumEndSpeed
public import MandelbrotArea.RadialSumEndAbel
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
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# An elementary finite value for the balanced hypergeometric model at the critical argument
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Endpoint

open Susceptibility Rotation
open Real (circleAverage)
open Complex (I)
variable {u v : ℂ} {r s : ℕ}

public theorem boundary (t : 0 < q) :
    average q 1 = (primitive q (-I)-primitive q I)/(2*(π:ℂ)*I*4^q) := by
  have y := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity)
    (arc_cont t) (fun _ e ↦ arc_deriv t e) (integrable q)
  unfold average
  rw [Real.circleAverage_def]
  simp only [Complex.ofReal_one,one_mul]
  change (2*π)⁻¹ • (∫ θ in (0:ℝ)..2*π, G q (unit θ)) = _
  rw [y,arc,arc,path_one,path_zero,unit_one,unit_zero,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

@[expose] public def weight (q j : ℕ) : ℝ :=
  if j = q then 1/2 else -Real.sin (((j:ℝ)-q)*π/2) / (π*((j:ℝ)-q))

public lemma endpoint_difference (q j : ℕ) :
    basic q j (-I)-basic q j I = 2*(π:ℂ)*I*(weight q j:ℂ) := by
  rw [basic,basic,weight]
  by_cases b : j = q
  · rw [ite_eq_left b,ite_eq_left b,ite_eq_left b,neg_neg,Complex.log_I,Complex.log_neg_I]
    push_cast;ring
  rw [ite_eq_right b,ite_eq_right b,ite_eq_right b]
  have y : (-I)^((j:ℤ)-q) = Complex.exp (-(((j:ℂ)-q)*π/2)*I) := by
    rw [←Complex.exp_neg_pi_div_two_mul_I,←Complex.exp_int_mul]
    push_cast
    congr 1;ring
  have z : I^((j:ℤ)-q) = Complex.exp (((j:ℂ)-q)*π/2*I) := by
    conv_lhs => rw [←Complex.exp_pi_div_two_mul_I,←Complex.exp_int_mul]
    push_cast
    congr 1;ring
  rw [y,z,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  push_cast
  have h := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have a : (j:ℂ)-q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast b)
  field_simp
  ring

@[expose] public def value (q : ℕ) : ℂ :=
  (∑ j ∈ Finset.range (4*q+1), (poly q).coeff j * weight q j) / 4^q

public theorem finite_average (t : 0 < q) : average q 1 = value q := by
  have y : primitive q (-I)-primitive q I =
      2*(π:ℂ)*I * (∑ j ∈ Finset.range (4*q+1), (poly q).coeff j * weight q j) := by
    rw [primitive,primitive,←Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [←mul_sub,endpoint_difference];ring
  rw [boundary t,y,value]
  have h := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have b := Complex.I_ne_zero
  field_simp

public theorem evaluation (t : 0 < q) :
    (Forward.choose q:ℂ)/16^q * Hyper.model q (1/16) = value q :=
  (model_average t).trans (finite_average t)

public theorem finite (t : 0 < q) :
    Hyper.model q (1/16) = 4^q / (Forward.choose q:ℂ) *
      ∑ j ∈ Finset.range (4*q+1), (poly q).coeff j * weight q j := by
  have b := evaluation t
  have h : (Forward.choose q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Forward.choose_pos q).ne'
  rw [value,show (16:ℂ)^q=4^q*4^q by rw [←mul_pow];norm_num] at b
  field_simp at b ⊢
  linear_combination b

end TracePair.Endpoint

end
end MandelbrotArea.Periods.RadialSum
