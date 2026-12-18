module

public import MandelbrotArea.CenterInradius
public import MandelbrotArea.AntipodalSimple
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Factoring the critical orbit equations without multiplicity

For k = 0 the roots are periodic critical parameters. For k > 0
the second summand is an earlier critical value. The same monic
degree and simplicity conclusions hold throughout the triangular
range 0 ≤ k ≤ n.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

open Polynomial

@[expose] public def equation (n k : ℕ) (z : ℂ) :=
  critical n z + point z 0 k

@[expose] public def poly (n : ℕ) : ℕ → ℂ[X]
  | 0 => (gleason n).map (algebraMap ℤ ℂ)
  | k+1 => (gleason n + gleason k).map (algebraMap ℤ ℂ)

@[expose] public def params (n k : ℕ) := (poly n k).roots.toFinset

public lemma at_zero (n : ℕ) : equation n 0 = critical n := by
  ext z : 1
  simp [equation,point]

public lemma at_succ (n k : ℕ) : equation n (k+1) = fun z ↦ critical n z + critical k z := by
  ext z : 1
  rw [equation,point,zero_start]

public theorem eval_poly (n k : ℕ) (z : ℂ) : (poly n k).eval z = equation n k z := by
  cases k with
  | zero => rw [poly,eval_map,← aeval_def,gleason_eval,at_zero]
  | succ k => rw [poly,eval_map,← aeval_def,map_add,gleason_eval,gleason_eval,at_succ]

public theorem degree (l : k ≤ n) : (poly n k).Monic ∧ (poly n k).natDegree = 2^n := by
  obtain ⟨h,b⟩ := gleason_monic n
  cases k with
  | zero =>
    rw [poly]
    exact ⟨h.map _,(h.natDegree_map _).trans b⟩
  | succ k =>
    have s : (gleason k).natDegree < (gleason n).natDegree := by
      rw [(gleason_monic _).2,b]
      exact pow_lt_pow_right₀ (by decide) l
    have u := h.add_of_left (degree_lt_degree s)
    rw [poly,u.natDegree_map,natDegree_add_eq_left_of_natDegree_lt s,b]
    exact ⟨u.map _,rfl⟩

public theorem simple (l : k ≤ n) (e : equation n k z = 0) :
    deriv (equation n k) z ≠ 0 := by
  cases k with
  | zero => rw [at_zero] at e ⊢; exact center_simple e
  | succ k =>
    rw [at_succ] at e ⊢
    rw [((critical_entire _ _).hasDerivAt.fun_add (critical_entire _ _).hasDerivAt).deriv]
    exact Renorm.Transverse.antipodal_simple e (by omega)

public lemma nodup (l : k ≤ n) : (poly n k).roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro x
  rw [count_roots]
  by_contra! w
  have e : (poly n k).eval x = 0 :=
    isRoot_iterate_derivative_of_lt_rootMultiplicity (Nat.zero_lt_of_lt w)
  have g := simple l ((eval_poly _ _ _).symm.trans e)
  rw [show equation n k = fun z ↦ (poly n k).eval z from funext fun _ ↦ (eval_poly _ _ _).symm,
    Polynomial.deriv] at g
  exact g (isRoot_iterate_derivative_of_lt_rootMultiplicity w)

public theorem card (l : k ≤ n) : (params n k).card = 2^n := by
  rw [params,Multiset.toFinset_card_of_nodup (nodup l),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,(degree l).2]

public theorem mem (l : k ≤ n) : z ∈ params n k ↔ equation n k z = 0 := by
  rw [params,Multiset.mem_toFinset,mem_roots (degree l).1.ne_zero,IsRoot,eval_poly]

@[expose] public def factors (s : Finset ℂ) (z : ℂ) := ∏ a ∈ s, (z-a)

public theorem product (l : k ≤ n) (z : ℂ) : equation n k z = factors (params n k) z := by
  rw [← eval_poly,(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (degree l).1,
    factors,Finset.prod,params,Multiset.toFinset_val,(nodup l).dedup]

end
end MandelbrotArea.Periods.CenterCount
