module

public import MandelbrotArea.RadialSumPairSteps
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
# Positive rational recursion for the joint holomorphic moments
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

open scoped Classical

@[expose] public def count (n : ℕ) := Fintype.card (States n)
@[expose] public def width (n : ℕ) := Fintype.card (Pick n)

public theorem count_pos (n : ℕ) : 0 < count n := Fintype.card_pos
public theorem width_pos (n : ℕ) : 0 < width n := Fintype.card_pos

public theorem count_step (n : ℕ) : count (n+1) = width n * count n := by
  rw [count,← Fintype.card_congr (splitStates n),Fintype.card_prod]
  rfl

public theorem powers_sum {I : Type} [Fintype I]
    [t : Fintype (Equiv.Perm I × Equiv.Perm I)] (v : I → ℂ) (j : ℕ) :
    (∑ h, pairing v h ^ j) = powers v j := by
  unfold powers
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

public theorem scaled_sums (p k j : ℕ) :
    ∃ q : ℚ, 0 ≤ q ∧
      (∑ h : Coupling p, ((k:ℂ)*pairing (chart p k) h)^j) = q := by
  obtain ⟨q,t,e⟩ := nonnegative_rational p k j
  refine ⟨(k:ℚ)^j * q,by positivity,?_⟩
  simp only [chart_eq,mul_pow,← Finset.mul_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,← e]
  exact congrArg ((k:ℂ)^j * ·) (powers_sum _ _)

public theorem one_step (n j : ℕ) :
    ∃ q : ℚ, 0 ≤ q ∧ (∑ h : Pick n, increment n h ^ j) = q :=
  scaled_sums (atPeriod n) (atOrder n) j

@[expose] public def localMoment (n j : ℕ) := (one_step n j).choose

public lemma local_nonneg (n j : ℕ) : 0 ≤ localMoment n j := (one_step n j).choose_spec.1

public lemma local_eq (n j : ℕ) :
    (localMoment n j:ℂ) = ∑ h : Pick n, increment n h ^ j := (one_step n j).choose_spec.2.symm

public lemma local_zero (n : ℕ) : localMoment n 0 = width n := by
  apply Rat.cast_injective (α:=ℂ)
  rw [local_eq]
  simp [width]

@[expose] public def joint : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n+1, j => ∑ k ∈ Finset.range (j+1),
      localMoment n k * joint n (j-k) * (j.choose k:ℚ)

public theorem joint_nonneg (n j : ℕ) : 0 ≤ joint n j := by
  induction n generalizing j with
  | zero => simp [joint]
  | succ n ih =>
    rw [joint]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (local_nonneg n k) (ih _)) (Nat.cast_nonneg _)

public theorem joint_eq (n j : ℕ) :
    (joint n j:ℂ) = ∑ h : States n, point h ^ j := by
  induction n generalizing j with
  | zero => simp [joint,point]
  | succ n ih =>
    rw [joint,← Equiv.sum_comp (splitStates n) (fun h ↦ point h ^ j)]
    have v (i : Pick n × States n) : point (splitStates n i) =
        increment n i.1 + point i.2 := next_point i.1 i.2
    simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,ih,local_eq,v,add_pow]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.range (j+1))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum,Finset.sum_mul]

@[expose] public def average (n j : ℕ) := joint n j / (count n:ℚ)

public theorem average_mono (j : ℕ) : Monotone (fun n ↦ average n j) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have h : (width n:ℚ) * joint n j ≤ joint (n+1) j := by
    rw [joint,Finset.sum_range_succ',local_zero,Nat.sub_zero,Nat.choose_zero_right,
      Nat.cast_one,mul_one]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (local_nonneg _ _) (joint_nonneg _ _)) (Nat.cast_nonneg _))
  have c : (0:ℚ) < width n := by exact_mod_cast width_pos n
  have d : (0:ℚ) < count n := by exact_mod_cast count_pos n
  rw [average,average,count_step,Nat.cast_mul,div_le_div_iff₀ d (mul_pos c d),
    ← mul_assoc,mul_comm _ (width n:ℚ)]
  exact mul_le_mul_of_nonneg_right h d.le

public theorem average_one (n j : ℕ) : 1 ≤ average n j := by
  have c : count 0 = 1 := by simp [count,States]
  exact (show 1 = average 0 j by simp [average,c,joint]).trans_le (average_mono j (Nat.zero_le n))

end TracePair

end
end MandelbrotArea.Periods.RadialSum
