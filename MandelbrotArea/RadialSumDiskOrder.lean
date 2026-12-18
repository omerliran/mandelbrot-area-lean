module

public import MandelbrotArea.RadialSumBandExponential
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
# Monotonicity of normalized transfer traces at every offset
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Disk

open Susceptibility Rotation Forward Transfer Deform
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

public lemma leg_step (k : ℕ) (v : i ≤ 2*j) :
    (k+1+2*j).choose (2*j-i) * (k+i+1) ≤
      (k+2*j).choose (2*j-i) * ((k+j+1) * 2) := by
  rw [Transfer.recurrence k v]
  exact Nat.mul_le_mul_left _ (by omega)

public theorem walk_step (k n i j d : ℕ) :
    walk (k+1) n i j d * (k+i+1) ≤ walk k n i j d * (k+j+1) * 2^n := by
  induction n generalizing i d with
  | zero =>
    by_cases h : i=j ∧ d=0 <;> simp [walk,h]
  | succ n ih =>
    rw [walk,walk]
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun r e ↦ ?_
    have v := ends_iff.mp e
    have u := Nat.mul_le_mul (leg_step k v.2.1) (ih r (d-(2*r-i)))
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k+r+1 by omega)
    refine le_trans (le_of_eq (by ring)) (u.trans_eq ?_)
    rw [pow_succ]
    ring

public theorem trace_step (k n m : ℕ) :
    Transfer.trace (k+1) n m ≤ Transfer.trace k n m * 2^n := by
  rw [Transfer.trace,Transfer.trace,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Nat.le_of_mul_le_mul_right (by rw [mul_right_comm _ ((2:ℕ)^n)];exact walk_step k n i i m)
    (by positivity : 0 < k+i+1)

public theorem trace_upper (k n m : ℕ) :
    Transfer.trace k n m ≤ Transfer.trace 0 n m * (2^n)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,←mul_assoc]
    exact (trace_step _ _ _).trans (Nat.mul_le_mul_right _ ih)

@[expose] public def scaledTrace (n m k : ℕ) :=
  (m:ℝ) * (Transfer.trace k n m:ℝ) / ((n:ℝ) * (2^n)^k)

public lemma scaledTrace_nonneg (n m k : ℕ) : 0 ≤ scaledTrace n m k := by
  unfold scaledTrace
  positivity

public lemma scaledTrace_step (t : 0 < n) (m k : ℕ) : scaledTrace n m (k+1) ≤ scaledTrace n m k := by
  have h : (Transfer.trace (k+1) n m:ℝ) ≤ (Transfer.trace k n m:ℝ) * 2^n :=
    by exact_mod_cast trace_step k n m
  rw [scaledTrace,scaledTrace,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
    (by positivity)).trans_eq ?_
  rw [pow_succ]
  ring

public theorem short_next (t : 0 < n) (e : 0 < m) (u : 3*m < 2^n) (k : ℕ) :
    Rotation.short (m-1) n (n*(k+1)) =
      (((scaledTrace n m k - scaledTrace n m (k+1)) / (↑(k+1):ℝ):ℝ):ℂ) := by
  obtain ⟨N⟩ := has_motion t
  have b := short_formula N e u (Nat.succ_pos k)
  rw [Nat.cast_add_one,Transfer.trace_eq,←Nat.cast_add_one (R:=ℂ) k,Transfer.trace_eq] at b
  have a : (n:ℂ) ≠ 0 := by exact_mod_cast t.ne'
  rw [b,scaledTrace,scaledTrace,pow_mul,pow_succ]
  push_cast
  rw [pow_succ ((2:ℂ)^n) k]
  have y : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

public theorem short_trace (t : 0 < n) (e : 0 < m) (u : 3*m < 2^n) (v : 0 < k) :
    ‖Rotation.short (m-1) n (n*k)‖ ≤ (m:ℝ) * ‖closed 1 n m‖ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
  rw [short_next t e u,Complex.norm_real,Real.norm_of_nonneg
    (div_nonneg (sub_nonneg.mpr (scaledTrace_step t m k)) (Nat.cast_nonneg _)),trace_one,Complex.norm_natCast]
  refine (div_le_self (sub_nonneg.mpr (scaledTrace_step t m k)) (by exact_mod_cast v)).trans
    ((sub_le_self _ (scaledTrace_nonneg _ _ _)).trans ?_)
  refine (antitone_nat_of_succ_le (scaledTrace_step t m) (Nat.zero_le k)).trans ?_
  rw [scaledTrace,pow_zero,mul_one]
  exact div_le_self (by positivity) (by exact_mod_cast t)

end TracePair.Disk

end
end MandelbrotArea.Periods.RadialSum
