module

public import MandelbrotArea.TreeArithmeticDelete
public import MandelbrotArea.AreaDisks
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
# Removing arbitrary centers by normalized products
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open Renorm

/-- The polynomial vanishes at the chosen points and equals one at c
whenever c is not among them. -/
@[expose] public def mask (c : ℂ) (T : Finset ℂ) (z : ℂ) :=
  ∏ a ∈ T, (z-a)/(c-a)

public lemma mask_zero {T : Finset ℂ} (u : a ∈ T) (c : ℂ) : mask c T a = 0 :=
  Finset.prod_eq_zero u (by simp)

public lemma mask_moments (T : Finset ℂ) (d : T.card + i < n) (c : ℂ) :
    (∑ a ∈ candidates (n+1), a^i * mask c T a * treeWeight (n+1) a) = 0 := by
  induction T using Finset.induction_on generalizing i with
  | empty =>
    simp only [Finset.card_empty,zero_add] at d
    simpa only [mask,Finset.prod_empty,mul_one] using
      (tree_moments d.le).trans (ite_eq_right d.ne)
  | @insert z T h ih =>
    rw [Finset.card_insert_of_notMem h] at d
    have v := congrArg (fun x ↦ (x - z*(∑ a ∈ candidates (n+1),
        a^i * mask c T a * treeWeight (n+1) a))/(c-z))
      (ih (i:=i+1) (by omega))
    conv at v => rhs; rw [ih (i:=i) (by omega),mul_zero,sub_zero,zero_div]
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div] at v
    refine Eq.trans (Finset.sum_congr rfl ?_) v
    intro a _
    simp only [mask,Finset.prod_insert h,pow_succ]
    ring

public lemma masked_cauchy {T : Finset ℂ} (d : T.card ≤ n) (u : c ∉ T)
    (m : c ∉ candidates (n+1)) :
    treeMass (n+1) c =
      -∑ a ∈ candidates (n+1), mask c T a * treeWeight (n+1) a / (c-a) := by
  induction T using Finset.induction_on with
  | empty => simpa [mask] using tree_cauchy m
  | @insert z T h ih =>
    rw [Finset.card_insert_of_notMem h] at d
    rw [Finset.mem_insert,not_or] at u
    rw [ih (by omega) u.2]
    have t := mask_moments (n:=n) (i:=0) T (by omega) c
    simp only [pow_zero,one_mul] at t
    apply congrArg Neg.neg
    conv => lhs; rw [← sub_zero (∑ a ∈ candidates (n+1),
      mask c T a * treeWeight (n+1) a / (c-a)),← zero_div (c-z),
      ← t,Finset.sum_div,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a b
    have p : c-a ≠ 0 := sub_ne_zero.mpr fun e ↦ m (e ▸ b)
    have q := sub_ne_zero.mpr u.1
    rw [mask,mask,Finset.prod_insert h]
    field_simp
    ring

end
end MandelbrotArea.Periods.Susceptibility
