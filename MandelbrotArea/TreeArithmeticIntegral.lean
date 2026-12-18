module

public import MandelbrotArea.TreeArithmeticProper
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Any exact cancellation of a preimage mass forces integrality
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open Renorm

@[expose] public def scaledInput (c : ℂ) (i : ℕ) := (-2*c)^i * reciprocal c i
@[expose] public def scaledMass (c : ℂ) (i : ℕ) := (-2*c)^i * treeMass i c

public lemma tree_rec (n : ℕ) (c : ℂ) :
    treeMass (n+1) c = -∑ j ∈ Finset.range (n+1), treeMass j c * reciprocal c (n+1-j) := by
  rw [treeMass,inverse_rec (series_start c),PowerSeries.coeff_one,
    ite_eq_right (Nat.succ_ne_zero _),zero_sub]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by
    rw [series,PowerSeries.coeff_mk]; rfl)

public lemma scaled_rec (n : ℕ) (c : ℂ) :
    scaledMass c (n+1) = -(∑ j ∈ Finset.range n, scaledMass c j * scaledInput c (n+1-j)) -
      scaledMass c n * scaledInput c 1 := by
  rw [scaledMass,tree_rec,mul_neg,Finset.mul_sum]
  have e : (∑ j ∈ Finset.range (n+1), (-2*c)^(n+1)*(treeMass j c * reciprocal c (n+1-j))) =
      ∑ j ∈ Finset.range (n+1), scaledMass c j * scaledInput c (n+1-j) := by
    refine Finset.sum_congr rfl fun j m ↦ ?_
    rw [scaledMass,scaledInput,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le
      (Finset.mem_range.mp m).le]
  rw [e,Finset.sum_range_succ,Nat.add_sub_cancel_left]
  ring

public lemma first_input (v : c ≠ 0) : scaledInput c 1 = -1 := by
  change (-2*c)^1 * (2*c*1)⁻¹ = -1
  field_simp

public lemma input_step (c : ℂ) (i : ℕ) :
    scaledInput c (i+1) = -(c/critical i c)*scaledInput c i := by
  rw [scaledInput,scaledInput,reciprocal,reciprocal,dyn_succ,mul_inv,mul_inv,pow_succ]
  ring

public lemma higher_input (h : ∀ i, critical i c ≠ 0) (i : ℕ) :
    ProperAt c (scaledInput c (i+2)) := by
  induction i with
  | zero =>
    have v : c ≠ 0 := h 0
    rw [input_step,first_input v,neg_mul_neg,mul_one]
    exact ProperAt.critical_ratio (h _)
  | succ i ih =>
    rw [input_step]
    exact (ProperAt.critical_ratio (h _)).neg.mul ih

public lemma higher_mass (h : ∀ i, critical i c ≠ 0) (i : ℕ) :
    ProperAt c (scaledMass c i - 1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases i with _|i
    · simpa [scaledMass,mass_zero] using ProperAt.zero c
    have v : c ≠ 0 := h 0
    rw [scaled_rec,first_input v,mul_neg,mul_one,sub_neg_eq_add,add_sub_assoc]
    apply ProperAt.add _ (ih i (by omega))
    apply ProperAt.neg
    apply ProperAt.sum
    intro j m
    have l := Finset.mem_range.mp m
    have u := higher_input h (i-j-1)
    rw [show i-j-1+2 = i+1-j by omega] at u
    have e := ((ih j (by omega)).mul u).add u
    rwa [sub_mul,one_mul,sub_add_cancel] at e

public theorem mass_integral (h : ∀ j, critical j c ≠ 0) (e : treeMass i c = 0) :
    IsIntegral ℤ c := by
  have t := higher_mass h i
  rw [scaledMass,e,mul_zero,zero_sub] at t
  exact t.integral

end
end MandelbrotArea.Periods.Susceptibility
