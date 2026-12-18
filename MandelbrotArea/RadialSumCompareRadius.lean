module

public import MandelbrotArea.RadialSumCompareWidth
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
# An explicit comparison radius tending to the cusp
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Compare

open Susceptibility Rotation Forward Transfer Deform Disk
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

@[expose] public def Ready (q : ℕ) := q.Prime ∧ 4 ≤ q ∧ Disk.rate q ≤ 17 ∧ 6*q^2 < 2^q

public lemma Ready.prime (t : Ready q) : q.Prime := t.1
public lemma Ready.large (t : Ready q) : 4 ≤ q := t.2.1
public lemma Ready.pos (t : Ready q) : 0 < q := t.prime.pos
public lemma Ready.rate_le (t : Ready q) : Disk.rate q ≤ 17 := t.2.2.1
public lemma Ready.order (t : Ready q) : 6*q^2 < 2^q := t.2.2.2

public lemma near (t : Ready q) (e : r ≤ width q * q) : q+r ≤ 2*width q*q := by
  have y := Nat.le_mul_of_pos_left q (width_pos t.pos)
  rw [Nat.mul_assoc]
  omega

public lemma frame (t : Ready q) (e : r ≤ width q * q) : Frame q r := by
  have h := (near t e).trans (Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 (width_le t.pos)))
  refine ⟨t.prime,t.large,lt_of_le_of_lt ?_ t.order⟩
  exact (Nat.mul_le_mul_left 3 h).trans_eq (by ring)

public theorem ready : ∀ᶠ n in atTop, Ready (Deform.prime n) := by
  have y := (tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (6:ℝ)
  rw [mul_zero] at y
  filter_upwards [prime_tendsto.eventually (eventually_ge_atTop 4),
    prime_tendsto.eventually (Disk.rate_limit.eventually_lt_const (by norm_num : (16:ℝ)<17)),
    prime_tendsto.eventually (y.eventually_lt_const zero_lt_one)] with n h e a
  refine ⟨is_prime n,h,e.le,?_⟩
  rw [div_pow,one_pow,←mul_assoc,←mul_div_assoc,mul_one,div_lt_one (by positivity)] at a
  exact_mod_cast a

@[expose] public def domain (q : ℕ) := Real.exp (-56/(width q:ℝ)) / Disk.rate q

public theorem domain_limit : Tendsto domain atTop (𝓝 (1/16)) := by
  have y := (tendsto_const_nhds (x:=(-56:ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop).comp width_limit)
  have a := (Real.continuous_exp.continuousAt.tendsto.comp y).div Disk.rate_limit (by norm_num)
  rw [Real.exp_zero] at a
  exact a

public lemma allowed (t : 0 < q) (e : ‖b‖ ≤ domain q) :
    ‖b‖ * Disk.rate q ≤ Real.exp (-56/(width q:ℝ)) := (le_div_iff₀ (Disk.rate_pos t)).mp e

public lemma inside (t : 0 < q) (e : ‖b‖ ≤ domain q) : ‖b‖ * Disk.rate q < 1 := by
  have := width_pos t
  exact (allowed t e).trans_lt
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity)))

public lemma radius_bound (t : 0 < q) (e : ‖b‖ ≤ domain q) : 16 * ‖b‖ < 1 := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (Disk.rate_lower t) (norm_nonneg _)).trans_lt (inside t e)

end TracePair.Compare

end
end MandelbrotArea.Periods.RadialSum
