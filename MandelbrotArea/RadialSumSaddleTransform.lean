module

public import MandelbrotArea.RadialSumSaddleLimit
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
# The elementary exponential rate of the actual Cauchy transform
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Saddle

open Susceptibility Rotation Forward Transfer Deform Compare
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

@[expose] public def ratio (q : ℕ) (x : ℝ) :=
  Inner.normalized q (location x) / Hyper.model q (location x)

public theorem ratio_limit (h : x ∈ Ioo 0 1) :
    Tendsto (fun n ↦ ‖ratio (Deform.prime n) x‖) atTop (𝓝 1) := by
  have y := (Compare.fixed_limit (location_pos h) (location_lt h)).norm
  rw [norm_one] at y
  exact y

public lemma actual_norm (h : x ∈ Ioo 0 1) (t : 0 < q) :
    ‖Deform.transform q (location x)‖ =
      (60/π)*‖ratio q x‖ * amount q x / q^3 := by
  have y := amount_pos h t
  have a : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne'
  have d := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have e := Complex.ofReal_ne_zero.mpr y.ne'
  have g : Deform.transform q (location x) =
      -((60:ℂ)/π)*ratio q x * (amount q x:ℂ) / q^3 := by
    rw [ratio,Inner.normalized,div_div,
      show 60*(Forward.choose q:ℂ)*(location x:ℂ)^q*Hyper.model q (location x) =
        60*(amount q x:ℂ) by rw [amount_eq t];ring]
    field_simp
  rw [g,norm_div,norm_mul,norm_mul,norm_neg,norm_div,norm_pow,Complex.norm_ofNat,
    Complex.norm_real,Complex.norm_natCast,Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le,Real.norm_of_nonneg y.le]

public theorem actual_log_rate (h : x ∈ Ioo 0 1) :
    Tendsto (fun n ↦ Real.log ‖Deform.transform (Deform.prime n) (location x)‖ /
      (Deform.prime n:ℝ)) atTop (𝓝 (Real.log (slope x))) := by
  have a := ratio_limit h
  have y := ((tendsto_const_nhds (x:=Real.log (60/π))).add
    (a.log one_ne_zero)).div_atTop (tendsto_natCast_atTop_atTop.comp prime_tendsto)
  have b := (y.add ((log_rate h).comp prime_tendsto)).sub
    ((log_small.const_mul (3:ℝ)).comp prime_tendsto)
  rw [zero_add,mul_zero,sub_zero] at b
  refine b.congr' ?_
  filter_upwards [a.eventually_const_lt zero_lt_one] with n i
  have v := (is_prime n).pos
  have g := amount_pos h v
  conv_rhs => rw [actual_norm h v,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) g.ne',Real.log_mul (by positivity) i.ne',Real.log_pow]
  simp only [comp_apply,Nat.cast_ofNat]
  ring

public theorem actual_rate (h : x ∈ Ioo 0 1) :
    Tendsto (fun n ↦ ‖Deform.transform (Deform.prime n) (location x)‖ ^
      ((Deform.prime n:ℝ)⁻¹)) atTop (𝓝 (slope x)) := by
  have y := Real.continuous_exp.continuousAt.tendsto.comp (actual_log_rate h)
  rw [Real.exp_log (slope_pos h)] at y
  refine y.congr' ?_
  filter_upwards [(ratio_limit h).eventually_const_lt zero_lt_one] with n e
  have v := (is_prime n).pos
  have g := amount_pos h v
  have a : 0 < ‖Deform.transform (Deform.prime n) (location x)‖ := by
    rw [actual_norm h v]
    positivity
  rw [comp_apply,Real.rpow_def_of_pos a,div_eq_mul_inv]

end TracePair.Saddle

end
end MandelbrotArea.Periods.RadialSum
