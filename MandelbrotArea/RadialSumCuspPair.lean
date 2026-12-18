module

public import MandelbrotArea.RadialSumCuspStride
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
# Summable arithmetic test on the critical energy
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cusp

open Susceptibility Rotation Forward Transfer Deform Disk Endpoint
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

@[expose] public def ticket (q n : ℕ) := if q ∣ n then -(Rotation.coefficient 1 n).re else 0

public lemma ticket_zero (q : ℕ) : ticket q 0 = 0 := by simp [ticket,Rotation.coefficient]

public lemma ticket_bound (q n : ℕ) : ‖ticket q n‖ ≤ 1 / n := by
  unfold ticket
  split
  · rw [norm_neg,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (Rotation.coefficient_bound _ _)
  rw [norm_zero]
  positivity

public lemma ticket_eq (q n j : ℕ) :
    (if n ∣ j then ticket q n else 0) = -(paid q n j).re := by
  by_cases h : n ∣ j <;> by_cases u : q ∣ n <;> simp [paid,ticket,h,u]

public lemma ticket_sum (t : q.Prime) (u : 0 < j) :
    HasSum (fun n ↦ if n ∣ j then ticket q n else 0) (amount q j) := by
  have a : HasSum (fun n ↦ paid q n j) (-(amount q j:ℂ)) := by
    rw [←paid_sum t u (le_refl j)]
    refine hasSum_sum_of_ne_finset_zero fun n h ↦ ?_
    have e : ¬ n ∣ j := fun y ↦ h (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_of_dvd u y)))
    simp [paid,e]
  have b := (Complex.hasSum_re a).neg
  rw [Complex.neg_re,Complex.ofReal_re,neg_neg] at b
  exact b.congr_fun fun n ↦ ticket_eq q n j

@[expose] public def contribution (q : ℕ) (x : ℝ) (n j : ℕ) :=
  (if n ∣ j then ticket q n else 0) * mode q x j

public lemma contribution_sum (t : q.Prime) (h : x ∈ Ioo 0 1) (n : ℕ) :
    HasSum (contribution q x n) (ticket q n * stride q x n) := by
  rcases Nat.eq_zero_or_pos n with rfl|e
  · unfold contribution;simp [ticket_zero]
  have i : Injective (fun j ↦ n*j) := fun _ _ g ↦ Nat.mul_left_cancel e g
  refine (i.hasSum_iff (fun j a ↦ ?_)).mp ?_
  · have w : ¬ n ∣ j := by rintro ⟨k,rfl⟩;exact a ⟨k,rfl⟩
    simp [contribution,w]
  exact ((stride_sum t h e).mul_left _).congr_fun fun j ↦ by simp [contribution]

public lemma contribution_norm (t : q.Prime) (h : x ∈ Ioo 0 1) (n : ℕ) :
    HasSum (fun j ↦ ‖contribution q x n j‖) (‖ticket q n‖ * stride q x n) := by
  rcases Nat.eq_zero_or_pos n with rfl|e
  · simp [contribution,ticket_zero]
  have i : Injective (fun j ↦ n*j) := fun _ _ g ↦ Nat.mul_left_cancel e g
  refine (i.hasSum_iff (fun j a ↦ ?_)).mp ?_
  · have w : ¬ n ∣ j := by rintro ⟨k,rfl⟩;exact a ⟨k,rfl⟩
    simp [contribution,w]
  exact ((stride_sum t h e).mul_left _).congr_fun fun j ↦ by
    simp [contribution,mode_nonneg]

public lemma weight_upper (t : q.Prime) (h : x ∈ Ioo 0 1) (n : ℕ) :
    ‖ticket q n‖ * stride q x n ≤ 1 / (n:ℝ)^2 * total q x := by
  rcases Nat.eq_zero_or_pos n with rfl|e
  · simp [ticket_zero]
  refine (mul_le_mul_of_nonneg_right (ticket_bound q n) (stride_nonneg _ _ _)).trans ?_
  field_simp
  exact stride_upper t h e

public lemma squares : Summable (fun n : ℕ ↦ (1:ℝ)/(n:ℝ)^2) :=
  Real.summable_one_div_nat_pow.mpr (by decide)

public theorem contribution_summable (t : q.Prime) (h : x ∈ Ioo 0 1) :
    Summable (uncurry (contribution q x)) := by
  apply Summable.of_norm
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun n ↦ (contribution_norm t h n).summable,?_⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg (fun _ ↦ norm_nonneg _))
    (fun n ↦ ?_) (squares.mul_right (total q x))
  exact (contribution_norm t h n).tsum_eq.le.trans (weight_upper t h n)

@[expose] public def combined (q : ℕ) (x : ℝ) := ∑' n, ticket q n * stride q x n

public lemma combined_sum (t : q.Prime) (h : x ∈ Ioo 0 1) :
    HasSum (fun n ↦ ticket q n * stride q x n) (combined q x) := by
  have a := (contribution_summable t h).hasSum.prod_fiberwise (contribution_sum t h)
  exact a.summable.hasSum

public lemma weighted_sum (t : q.Prime) (h : x ∈ Ioo 0 1) :
    HasSum (fun j ↦ amount q j * mode q x j) (combined q x) := by
  have s := contribution_summable t h
  have a := s.hasSum.prod_fiberwise (contribution_sum t h)
  have b := s.prod_symm.hasSum
  rw [show (∑' z : ℕ × ℕ, uncurry (contribution q x) z.swap) =
    ∑' z, uncurry (contribution q x) z from (Equiv.prodComm ℕ ℕ).tsum_eq _] at b
  rw [←a.tsum_eq] at b
  refine b.prod_fiberwise fun j ↦ ?_
  rcases Nat.eq_zero_or_pos j with rfl|u
  · simp [uncurry,contribution,mode_zero]
  exact (ticket_sum t u).mul_right _

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
