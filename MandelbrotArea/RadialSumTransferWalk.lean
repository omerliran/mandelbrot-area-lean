module

public import MandelbrotArea.RadialSumTransferCatalan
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
# Positive integer recurrences and a coefficientwise comparison of consecutive exponents
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Transfer

open Susceptibility Rotation Forward
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ}

@[expose] public def walk (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,i,j,d => if i=j ∧ d=0 then 1 else 0
  | n+1,i,j,d =>
    ∑ r ∈ ends i d, (k+2*r).choose (2*r-i) * walk k n r j (d-(2*r-i))

@[expose] public def trace (k n m : ℕ) := ∑ i ∈ Finset.Icc 1 m, walk k n i i m

public lemma chain_walk (k n i j d : ℕ) :
    chain (k+1:ℂ) n i j d = (walk k n i j d:ℂ) := by
  induction n generalizing i d with
  | zero => simp [chain,walk]
  | succ n ih =>
    rw [chain,walk,Nat.cast_sum]
    refine Finset.sum_congr rfl fun r e ↦ ?_
    have h := ends_iff.mp e
    rw [leg_positive,ih,show k+i+(2*r-i)=k+2*r by omega,Nat.cast_mul]

public lemma trace_eq (k n m : ℕ) : closed (k+1:ℂ) n m = (trace k n m:ℂ) := by
  simp only [closed,trace,chain_walk,Nat.cast_sum]

public lemma trace_one (n m : ℕ) : closed 1 n m = (trace 0 n m:ℂ) := by
  simpa using trace_eq 0 n m

public lemma trace_two (n m : ℕ) : closed 2 n m = (trace 1 n m:ℂ) := by
  simpa only [Nat.cast_one,one_add_one_eq_two] using trace_eq 1 n m

public lemma recurrence (k : ℕ) (v : i ≤ 2*j) :
    (k+1+2*j).choose (2*j-i) * (k+i+1) = (k+2*j).choose (2*j-i) * (k+2*j+1) := by
  rw [Nat.choose_mul_succ_eq,show k+2*j+1-(2*j-i)=k+i+1 by omega,add_right_comm k]

public lemma double (k : ℕ) (u : 0 < j) :
    (k+2*j+1)*(k+2)*2 ≤ (k+j+1)*(k+3)*2^j := by
  rcases Nat.eq_or_lt_of_le u with y|y
  · subst j
    exact le_of_eq (by ring)
  have h := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) y
  refine le_trans ?_ (Nat.mul_le_mul_left _ h)
  norm_num
  nlinarith

public lemma comparison (k : ℕ) (v : i ≤ 2*j) (u : 0 < j) :
    (k+1+2*j).choose (2*j-i) * (k+i+1) * (k+2) * 2 ≤
      (k+2*j).choose (2*j-i) * (k+j+1) * (k+3) * 2^j := by
  rw [recurrence k v]
  simpa only [mul_assoc] using Nat.mul_le_mul_left ((k+2*j).choose (2*j-i)) (double k u)

public theorem walk_le (k n i j d : ℕ) :
    walk (k+1) n i j d * (k+i+1) * (k+2)^n * 2^(n+j) ≤
      walk k n i j d * (k+j+1) * (k+3)^n * 2^(d+i) := by
  induction n generalizing i d with
  | zero =>
    by_cases h : i=j ∧ d=0
    · simp [walk,h]
    simp [walk,h]
  | succ n ih =>
    rw [walk,walk]
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun r e ↦ ?_
    have v := ends_iff.mp e
    have u := Nat.mul_le_mul (comparison k v.2.1 v.1) (ih r (d-(2*r-i)))
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k+r+1 by omega)
    refine le_trans (le_of_eq ?_) (u.trans_eq ?_)
    · rw [pow_succ,show n+1+j=n+j+1 by omega,pow_succ]
      ring
    rw [pow_succ (k+3) n,show d+i=r+(d-(2*r-i)+r) by omega,pow_add 2 r]
    ring

public theorem trace_le (k n m : ℕ) :
    trace (k+1) n m * (k+2)^n * 2^n ≤ trace k n m * (k+3)^n * 2^m := by
  simp only [trace,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := walk_le k n i i m
  rw [pow_add,pow_add] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (k+i+1)*2^i by positivity)
  convert h using 1 <;> ring

@[expose] public def binom (n m : ℕ) := (m-1+(m-n)).choose (m-n)

public theorem trace_base (t : 0 < n) (e : n ≤ m) (v : 3*m < 2^n) (h : m < 2*n) :
    m * trace 0 n m = 2^n * n * binom n m := by
  have y := first_band t e v h
  rw [trace_one] at y
  unfold binom
  exact_mod_cast y

public theorem trace_bound (t : 0 < n) (e : n ≤ m) (v : 3*m < 2^n) (h : m < 2*n)
    (k : ℕ) :
    m * trace k n m ≤ (k+2)^n * n * binom n m * 2^(k*(m-n)) := by
  induction k with
  | zero => simp [trace_base t e v h]
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (k+2)^n * 2^n by positivity)
    have a := Nat.mul_le_mul_left m (trace_le k n m)
    have b := Nat.mul_le_mul_right ((k+3)^n * 2^m) ih
    rw [show k+1+2=k+3 by omega]
    refine le_trans (le_of_eq (by ring)) (a.trans (le_trans (le_of_eq (by ring)) (b.trans_eq ?_)))
    rw [show (k+1)*(m-n)=k*(m-n)+(m-n) by ring,pow_add 2 (k*(m-n)),
      show (2:ℕ)^m = 2^n*2^(m-n) by rw [←pow_add,Nat.add_sub_of_le e]]
    ring

end TracePair.Transfer

end
end MandelbrotArea.Periods.RadialSum
