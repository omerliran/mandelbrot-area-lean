module

public import MandelbrotArea.RadialSumPairNormalized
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
# An exponential period estimate for every normalized rational moment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

namespace Means

open Bornology

@[expose] public def truncateWeight (P n j : ℕ) :=
  if atPeriod n < P then weight n j else 0

@[expose] public def cutoff (P : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, j => cutoff P n j + ∑ i ∈ Finset.range j,
      truncateWeight P n (i+1) * cutoff P n (j-(i+1)) * j.choose (i+1)

public lemma average_step (n j : ℕ) :
    (average (n+1) j:ℝ) = average n j + ∑ i ∈ Finset.range j,
      weight n (i+1) * (average n (j-(i+1)):ℝ) * j.choose (i+1) := by
  rw [average_succ,Finset.sum_range_succ',weight_zero,Nat.choose_zero_right,Nat.sub_zero,
    Nat.cast_one,mul_one,one_mul,add_comm]

public lemma budget_power (n j : ℕ) :
    budget (n+1) ^ j = budget n ^ j + ∑ i ∈ Finset.range j,
      amount n ^ (i+1) * budget n ^ (j-(i+1)) * j.choose (i+1) := by
  rw [budget_succ,add_pow,Finset.sum_range_succ',pow_zero,Nat.choose_zero_right,
    Nat.sub_zero,Nat.cast_one,mul_one,one_mul,add_comm]

public theorem cutoff_bounds (P n j : ℕ) : 0 ≤ cutoff P n j ∧ cutoff P n j ≤ (average n j:ℝ) := by
  induction n generalizing j with
  | zero => simp [cutoff,average,count,States,joint]
  | succ n ih =>
    have w (i : ℕ) : 0 ≤ truncateWeight P n i ∧ truncateWeight P n i ≤ weight n i := by
      unfold truncateWeight
      split_ifs <;> simp [weight_nonneg]
    rw [cutoff,average_step]
    refine ⟨add_nonneg (ih _).1 (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (w _).1 (ih _).1) (Nat.cast_nonneg _)),
      add_le_add (ih _).2 (Finset.sum_le_sum fun i _ ↦ ?_)⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (w _).2 (ih _).2 (ih _).1 (weight_nonneg _ _)) (Nat.cast_nonneg _)

public theorem cutoff_error {P : ℕ} (a : 3 ≤ P) (n j : ℕ) :
    2^(P-2) * ((average n j:ℝ) - cutoff P n j) ≤ budget n ^ j - 1 := by
  induction n generalizing j with
  | zero => simp [cutoff,average,count,States,joint,budget]
  | succ n ih =>
    rw [average_step,cutoff,budget_power,add_sub_add_comm,mul_add,← Finset.sum_sub_distrib,
      Finset.mul_sum,add_sub_right_comm]
    refine add_le_add (ih j) (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← sub_mul,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    unfold truncateWeight
    by_cases v : atPeriod n < P
    · rw [ite_eq_left v,← mul_sub,mul_left_comm]
      have t := ih (j-(i+1))
      refine (mul_le_mul_of_nonneg_left (t.trans (sub_le_self _ zero_le_one))
        (weight_nonneg n (i+1))).trans ?_
      exact mul_le_mul_of_nonneg_right (weight_bound _ _) (pow_nonneg (budget_pos _).le _)
    rw [ite_eq_right v,zero_mul,sub_zero,← mul_assoc]
    have b : (2:ℝ)^(P-2) ≤ 2^(atPeriod n-2) := by
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have l := (mul_le_mul_of_nonneg_right b (weight_nonneg n (i+1))).trans
      (centered (by omega) (Nat.succ_pos i))
    exact mul_le_mul l (average_bound _ _) (by exact_mod_cast
      (zero_lt_one.trans_le (average_one _ _)).le) (pow_nonneg (amount_nonneg _) _)

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
