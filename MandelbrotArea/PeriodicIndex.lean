module

public import MandelbrotArea.PeriodicTrace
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
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The holomorphic fixed point formula and the trace

Lagrange interpolation of the constant polynomial supplies the index
identity. Subtraction gains one power of the multiplier.
-/

open Set Filter Function Metric Polynomial
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


public lemma fixed_polynomial (s : Repelling c) (p : 0 < n) :
    periodPoly c n = Lagrange.nodal (fixed c n) id := by
  refine ((IsAlgClosed.splits _).eq_prod_roots_of_monic (monic_period c p)).trans ?_
  unfold Lagrange.nodal fixed Finset.prod
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (simple_period s p)]
  rfl

public lemma fixed_card (s : Repelling c) (p : 0 < n) :
    (fixed c n).card = 2^n := by
  have d (n : ℕ) : (iteratePoly c n).natDegree = 2^n := by
    induction n with
    | zero => simp [iteratePoly]
    | succ n ih =>
      have e : (C c).natDegree < (iteratePoly c n ^ 2).natDegree := by
        rw [natDegree_C,natDegree_pow,ih]
        positivity
      rw [iteratePoly,natDegree_add_eq_left_of_natDegree_lt e,natDegree_pow,ih,pow_succ']
  rw [← Lagrange.natDegree_nodal (s:=fixed c n) (v:=id),← fixed_polynomial s p,
    periodPoly,natDegree_sub_eq_left_of_natDegree_lt,d]
  rw [natDegree_X,d]
  exact one_lt_pow₀ (by decide) p.ne'

public theorem index_formula (s : Repelling c) (p : 0 < n) :
    ∑ z ∈ fixed c n, (mulAt c z n-1)⁻¹ = 0 := by
  have q : 1 < (fixed c n).card := by rw [fixed_card s p]; exact one_lt_pow₀ (by decide) p.ne'
  have b : degree (1:ℂ[X]) < (fixed c n).card := by
    rw [degree_one]
    exact_mod_cast (show 0 < (fixed c n).card by omega)
  have f := Lagrange.coeff_eq_sum (v:=id) injective_id.injOn b
  rw [coeff_one,ite_eq_right (show (fixed c n).card - 1 ≠ 0 by omega)] at f
  rw [f]
  apply Finset.sum_congr rfl
  intro z m
  rw [← period_derivative,fixed_polynomial s p,eval_one,one_div]
  have t := Lagrange.eval_nodal_derivative_eval_node_eq (v:=id) m
  simp only [id_eq,Lagrange.eval_nodal] at t
  rw [t]
  rfl

public theorem weighted_trace (s : Repelling c) (n : ℕ) :
    trace (n+1) c = -∑ z ∈ fixed c (n+1), (mulAt c z (n+1)*(mulAt c z (n+1)-1))⁻¹ := by
  rw [periodic_trace s,cycleTrace]
  apply eq_neg_of_add_eq_zero_left
  rw [← Finset.sum_add_distrib,← index_formula s (Nat.succ_pos n)]
  apply Finset.sum_congr rfl
  intro z m
  have h := repels s (Nat.succ_pos n) m
  have v := norm_pos_iff.mp (zero_lt_one.trans h)
  have u : mulAt c z (n+1)-1 ≠ 0 := sub_ne_zero.mpr fun e ↦ by rw [e,norm_one] at h; exact lt_irrefl _ h
  field_simp
  ring

end
end MandelbrotArea.Periods.Susceptibility
