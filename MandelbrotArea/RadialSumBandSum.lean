module

public import MandelbrotArea.RadialSumBandChannels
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
# Uniform error bounds for the prime sum of all active rows
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Band

open Susceptibility Rotation Forward Transfer Deform
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

@[expose] public def total (q r : ℕ) := ∑' n, channelAt q n (Inner.power (q+r))

public lemma size_bound (t : Window q r) :
    (Nat.cast ((q+r)^2+1):ℝ) ≤ 5*(q:ℝ)^2 := by
  have y : (↑(q+r):ℝ) ≤ 2*q := by exact_mod_cast t.less.le
  rw [Nat.cast_add_one,Nat.cast_pow]
  have a : (1:ℝ) ≤ (q:ℝ)^2 := one_le_pow₀ (by exact_mod_cast t.pos)
  linarith only [pow_le_pow_left₀ (by positivity) y 2,a]

public theorem sum_bound (t : Window q r) :
    ‖total q r - center q r‖ ≤ 405*π*(q:ℝ)^6 * expense q r := by
  let f := fun n ↦ channelAt q n (Inner.power (q+r)) - if n=q then center q r else 0
  have y : HasSum f (total q r - center q r) :=
    (Inner.summable t.prime (q+r)).hasSum.sub (hasSum_ite_eq q (center q r))
  have i : q ≤ (q+r)^2 := by
    rw [sq]
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.add_pos_left t.pos r))
  have a (n : ℕ) (e : n ∉ Finset.range ((q+r)^2+1)) : f n = 0 := by
    have h := Nat.lt_of_succ_le (Nat.not_lt.mp (mt Finset.mem_range.mpr e))
    unfold f
    rw [Inner.cut t.prime h,ite_eq_right (by omega : n ≠ q),sub_zero]
  rw [← y.tsum_eq,tsum_eq_sum a]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ ↦ channel_bound t n))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (size_bound t) (budget_pos t).le).trans_eq ?_
  rw [budget]
  ring

@[expose] public def normalized (q r : ℕ) :=
  (π:ℂ)/60 * (q:ℂ)^3 * Deform.test q (Inner.power (q+r)) / Forward.choose q / q^r

@[expose] public def factor (q r : ℕ) :=
  (q:ℝ)/(q+r:ℝ) * Rotation.weight q * (A q r / Forward.choose q) * (D q r / (q:ℝ)^r)

@[expose] public def constant (q r : ℕ) :=
  (q:ℂ)^5 / (2*(π:ℂ)*Forward.choose q*q^r)

public theorem normalized_eq (q r : ℕ) : normalized q r = constant q r * total q r := by
  rw [normalized,constant,total,Deform.test]
  have i : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  field_simp
  ring

public theorem factor_eq (t : Window q r) :
    (factor q r:ℂ) = constant q r * center q r := by
  have h : (q:ℂ) ≠ 0 := by exact_mod_cast t.prime.ne_zero
  have i : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have a : (q:ℂ)+r ≠ 0 := by rw [←Nat.cast_add];exact_mod_cast (Nat.add_pos_left t.pos r).ne'
  have e : (Forward.choose q:ℂ) ≠ 0 := by exact_mod_cast (choose_pos _).ne'
  rw [factor,constant,center,multiplier,mul_one,Rotation.scale,scale_power t.pos,
    show (↑(q+r-1):ℂ)+1=↑(q+r) by exact_mod_cast Nat.sub_add_cancel (Nat.add_pos_left t.pos r),
    extraction]
  push_cast
  field_simp

public theorem normalized_error (t : Window q r) :
    ‖normalized q r - (factor q r:ℂ)‖ ≤
      405/2 * Forward.relative 11 q * 8^r * (D q r / (q:ℝ)^r) := by
  rw [normalized_eq,factor_eq t,←mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left (sum_bound t) (norm_nonneg _)).trans_eq ?_
  rw [constant,norm_div,norm_pow,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,
    Complex.norm_real,Complex.norm_real,Complex.norm_ofNat,Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (choose_pos _).le,expense,Forward.relative]
  have e := choose_pos q
  have h : (q:ℝ) ≠ 0 := by exact_mod_cast t.prime.ne_zero
  field_simp

end TracePair.Band

end
end MandelbrotArea.Periods.RadialSum
