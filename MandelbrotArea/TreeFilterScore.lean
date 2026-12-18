module

public import MandelbrotArea.TreeFilterProduct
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
# An explicit cost for locating a new component after masking chosen centers
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open Renorm

/-- Absolute kernel weight, excluding the conformal radius and distance.
This is calculated before inserting any estimates for the component area. -/
@[expose] public def expense (c : ℂ) (T : Finset ℂ) (n : ℕ) :=
  ∑ a ∈ candidates n, ‖mask c T a‖ *
    ‖PowerSeries.coeff (n-duration a) (treeKernel a (duration a))‖

public lemma mask_scale {a : ℂ} (y : a ∈ centers) (d : c ≠ a)
    (T : Finset ℂ) (n : ℕ) :
    ‖mask c T a * treeWeight n a / (c-a)‖ *
      Real.sqrt (score c (componentOf ⟨a,y⟩)) =
    ‖mask c T a‖ * ‖PowerSeries.coeff (n-duration a) (treeKernel a (duration a))‖ := by
  let x : ↑centers := ⟨a,y⟩
  have t : central (componentOf x) = x := center_bijection.injective (central_spec _)
  have l : duration a-1 = index x := by rw [show duration a = _ from cycle x,Nat.add_sub_cancel]
  have k := jac_pos (componentOf x)
  have u : jac (componentOf x) = ‖centerDerivative a (index x)‖ := by rw [jac,t]; rfl
  have r := norm_pos_iff.mpr (sub_ne_zero.mpr d)
  rw [score,Real.sqrt_sq (mul_nonneg dist_nonneg k.le),t,u,dist_eq_norm,treeWeight,l,
    norm_div,norm_mul,norm_mul,norm_inv]
  change _ * (‖c-a‖*‖centerDerivative a (index x)‖) = _
  rw [u] at k
  field_simp

public lemma masking_bound {T : Finset ℂ} (d : T.card ≤ n)
    (u : c ∉ T) (m : c ∉ candidates (n+1)) {B : ℝ}
    (h : ∀ x : ↑centers, x.val ∈ candidates (n+1) → x.val ∉ T →
      B ≤ score c (componentOf x)) :
    ‖treeMass (n+1) c‖ * Real.sqrt B ≤ expense c T (n+1) := by
  rw [masked_cauchy d u m,norm_neg,expense]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a v ↦ ?_
  by_cases k : a ∈ T
  · simp [mask_zero k c]
  obtain ⟨j,_,w⟩ := candidate_iff.mp v
  have p : a ∈ centers := ⟨j,w⟩
  have e : c ≠ a := fun l ↦ m (l ▸ v)
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h ⟨a,p⟩ v k))
    (norm_nonneg _)).trans_eq (mask_scale p e T _)

/-- The test gives one center outside the prescribed finite set. -/
public theorem expose_center (s : InfiniteReturns c) {T : Finset ℂ} (d : T.card ≤ n)
    (u : c ∉ T) {B : ℝ}
    (b : expense c T (n+1) < ‖treeMass (n+1) c‖ * Real.sqrt B) :
    ∃ x : ↑centers, x.val ∈ candidates (n+1) ∧ x.val ∉ T ∧
      score c (componentOf x) < B := by
  by_contra! h
  exact b.not_ge (masking_bound d u (avoids s _) h)

end
end MandelbrotArea.Periods.Susceptibility
