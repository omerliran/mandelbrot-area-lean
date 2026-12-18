module

public import MandelbrotArea.RadialSumLogCommonEndpoint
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
# Finite rational arithmetic for the inverse-power movement polynomial
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Common

open Gap

open Post Post.Laurent

public lemma rational_sum (s : Finset ℕ) {F : ℕ → ℂ → ℂ}
    (h : ∀ i ∈ s, RationalJet (F i)) :
    RationalJet (fun c ↦ ∑ i ∈ s, F i c) := by
  have a := fun i t ↦ (h i t).analytic
  refine ⟨Finset.analyticAt_fun_sum _ a,fun q ↦ ?_⟩
  rw [coeff_fin _ a]
  exact Q.sum_mem fun i t ↦ (h i t).inside _

public theorem rational_trace (n : ℕ) : RationalJet (Laurent.trace n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e : Laurent.trace n = fun c ↦ n * sequence n c + (-1) *
        ∑ i ∈ Finset.range n, Laurent.trace i c * sequence (n-i) c := by
      funext c
      rw [neg_one_mul,← sub_eq_add_neg]
      exact extract_rec n (d:=fun i ↦ sequence i c) rfl
    rw [e]
    exact ((RationalJet.const (q_nat n)).mul (rational_sequence _)).add
      ((RationalJet.const (Q.neg_mem Q.one_mem)).mul
        (rational_sum _ (fun i t ↦ (ih _ (Finset.mem_range.mp t)).mul (rational_sequence _))))

public theorem arithmetic (j m : ℕ) :
    aggregate j (m+1) (m+1) =
      (if m ≤ j then (j+1:ℂ) * coeff (Laurent.trace (m+1)) (j-m) / (m+1:ℂ) else 0) -
      (2:ℂ)⁻¹^(m+1) * ((m+1+2*j+1).choose j:ℂ) := by
  by_cases d : m ≤ j
  · obtain ⟨N⟩ := has_motion (Nat.succ_pos m)
    have h : coeff N.repelling (j+1) = coeff (Laurent.trace (m+1)) (j-m) := by
      conv => lhs; rw [show j+1=j-m+(m+1) by omega,after_gap]
      apply coeff_congr
      filter_upwards [Laurent.same N] with c a
      rw [Post.regular,Laurent.trace,a]
    have a := Post.combined N (j+1)
    have t := N.fixed_coeff j
    simp only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one] at t
    rw [h] at a
    rw [aggregate_eq (dvd_refl _),ite_eq_left d]
    change (j+1:ℂ) * coeff (Gap.combined m) (j+1) / (m+1:ℂ) = _
    rw [div_eq_iff (Inverted.number m),sub_mul,div_mul_cancel₀ _ (Inverted.number m)]
    linear_combination -(j+1:ℂ)*a - t
  rw [ite_eq_right d,zero_sub,aggregate,powers (dvd_refl _) (Nat.succ_pos m) (by omega),neg_mul]

public theorem rational_aggregate (j m : ℕ) : aggregate j m m ∈ Q := by
  cases m with
  | zero => simpa only [aggregate,Nat.divisors_zero,Finset.erase_empty,Finset.sum_empty] using Q.zero_mem
  | succ m =>
    rw [arithmetic]
    apply Q.sub_mem
    · split_ifs
      · exact Q.div_mem (Q.mul_mem (Q.add_mem (q_nat j) Q.one_mem) ((rational_trace _).inside _))
          (Q.add_mem (q_nat m) Q.one_mem)
      exact Q.zero_mem
    exact Q.mul_mem (Q.pow_mem (Q.inv_mem q_two) _) (q_nat _)

public theorem rational_formula (j : ℕ) (t : z ∈ Q) : formula j z ∈ Q := by
  have a := Q.div_mem t q_two
  exact Q.sub_mem (Q.sum_mem fun i _ ↦ Q.mul_mem (rational_aggregate j i) (Q.pow_mem t _))
    (Q.div_mem
      (Q.sub_mem (Q.div_mem Q.one_mem (Q.pow_mem (Q.sub_mem Q.one_mem a) _))
        (Q.sum_mem fun i _ ↦ Q.mul_mem (q_nat _) (Q.pow_mem a _)))
      (Q.pow_mem a _))

public theorem rational_endpoint (j : ℕ) :
    ∃ r : ℚ, HasSum (fun p ↦ change j p 1) (r:ℂ) := by
  obtain ⟨r,t⟩ := rational_formula j Q.one_mem
  refine ⟨r,?_⟩
  change (r:ℂ) = formula j 1 at t
  exact t.symm ▸ boundary j

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
