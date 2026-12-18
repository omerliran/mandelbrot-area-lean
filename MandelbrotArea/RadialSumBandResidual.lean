module

public import MandelbrotArea.RadialSumBandPairs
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
# A uniformly summable error after removing the binomial main term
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

@[expose] public def extraction (q r : ℕ) : ℂ := 2*(D q r:ℂ)*A q r
@[expose] public def residue (q r d k : ℕ) :=
  Rotation.combined (q+r-1) (q*d) k + if d*k=1 then extraction q r else 0
@[expose] public def price (q r : ℕ) : ℝ := 20*(↑(q+r):ℝ) * expense q r

public lemma price_pos (t : Window q r) : 0 < price q r := by
  have := expense_pos q r
  have := t.pos
  unfold price
  positivity

public lemma residue_bound (t : Window q r) (e : 0 < d) (u : 0 < k) :
    ‖residue q r d k‖ ≤ 2^d * price q r := by
  rw [residue,price,←mul_assoc]
  rcases Nat.eq_or_lt_of_le (Nat.mul_pos e u) with b|h
  · have a : d=1 := by have := Nat.le_mul_of_pos_right d u; omega
    subst d
    rw [one_mul] at b
    subst k
    rw [mul_one,ite_eq_left rfl]
    refine (pair_error t).trans ?_
    have y : 1 ≤ (↑(q+r):ℝ) := by exact_mod_cast Nat.add_pos_left t.pos r
    exact mul_le_mul_of_nonneg_right (by rw [pow_one];linarith) (expense_pos _ _).le
  rw [ite_eq_right h.ne',add_zero]
  exact remainder_bound t e u h

@[expose] public def multiplier (q r d : ℕ) :=
  (Rotation.weight (q*d):ℂ) * Rotation.scale (q+r-1)

@[expose] public def error (q r d k : ℕ) :=
  multiplier q r d * (scaleAt q ^ (q*d*k) * k * residue q r d k)

public lemma multiplier_bound (q r d : ℕ) : ‖multiplier q r d‖ ≤ π := by
  rw [multiplier,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Rotation.weight_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Rotation.weight_bound _)).trans
    (Inner.scale_bound _)

public lemma error_bound (t : Window q r) (e : 0 < d) (k : ℕ) :
    ‖error q r d k‖ ≤ (1/4:ℝ)^k * (π * price q r) := by
  have l := price_pos t
  rcases Nat.eq_zero_or_pos k with a|u
  · simp only [error,a,Nat.cast_zero,mul_zero,zero_mul,norm_zero]
    positivity
  rw [error,norm_mul,norm_mul (scaleAt q ^ _ * _),norm_mul (scaleAt q ^ _),
    Complex.norm_natCast,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (multiplier_bound _ _ _)
    (residue_bound t e u) (norm_nonneg _) Real.pi_pos.le) (by positivity)).trans ?_
  rw [mul_left_comm π,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (tiny t.prime e u) (by positivity)

public theorem total_bound (t : Window q r) (e : 0 < d) :
    ‖∑' k, error q r d k‖ ≤ 2 * (π * price q r) := by
  have b := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_right (π * price q r)
  have y := Summable.of_norm_bounded b.summable (error_bound t e)
  refine (norm_tsum_le_tsum_norm y.norm).trans
    ((y.norm.tsum_le_tsum (error_bound t e) b.summable).trans ?_)
  rw [b.tsum_eq]
  exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg Real.pi_pos.le (price_pos t).le)

end TracePair.Band

end
end MandelbrotArea.Periods.RadialSum
