module

public import MandelbrotArea.TreeInverseInfinity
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
# Reconstructing the signed preimage mass from distinct centers
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

open Bornology

public lemma tree_off (b : c ∉ candidates n) : AnalyticAt ℂ (treeMass n) c := by
  have u (m : ℕ) (d : m ≤ n) : c ∉ candidates m := by
    intro t
    obtain ⟨k,v,y⟩ := candidate_iff.mp t
    exact b (candidate_iff.mpr ⟨k,v.trans_le d,y⟩)
  suffices ∀ j ≤ n, AnalyticAt ℂ (treeMass j) c from this _ le_rfl
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro v
    rcases j with _|j
    · rw [show treeMass 0 = fun _ ↦ 1 from funext mass_zero]
      exact analyticAt_const
    have q : (j+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have t (z : ℂ) : treeMass (j+1) z =
        -(∑ i ∈ Finset.range (j+1), treeMass i z*trace (j+1-i) z)/(j+1:ℂ) :=
      (eq_div_iff q).mpr ((mul_comm _ _).trans (tree_newton _ _))
    conv => arg 2; ext z; rw [t]
    refine (Finset.analyticAt_fun_sum _ ?_).fun_neg.fun_div analyticAt_const q
    intro i m
    have d := Finset.mem_range.mp m
    exact (ih i d (by omega)).fun_mul (outside_analytic (u _ (by omega)))

public lemma tree_decays (d : i ≤ n) :
    Tendsto (fun c ↦ c^i * treeMass (n+1) c) (cobounded ℂ) (𝓝 0) := by
  have t := (tendsto_inv₀_cobounded.pow (n+1-i)).mul (tree_limit (n+1))
  rw [zero_pow (by omega),zero_mul] at t
  apply t.congr'
  filter_upwards [far 0] with c e
  rw [inv_pow,show c^(n+1) = c^(n+1-i)*c^i by rw [← pow_add,Nat.sub_add_cancel (by omega)],
    mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero _ e)]

@[expose] public def treeNumerator (i : ℕ) (a z : ℂ) :=
  if z=0 then -treeWeight i a else z*treeMass i (a+z)

public lemma numerator_at (m : a ∈ candidates i) : AnalyticAt ℂ (treeNumerator i a) 0 := by
  obtain ⟨H,t,r,e⟩ := tree_fills m
  apply t.congr
  rw [eventuallyEq_iff_exists_mem] at e
  obtain ⟨S,p,d⟩ := e
  obtain ⟨U,o,v,j⟩ := mem_nhdsWithin.mp p
  filter_upwards [o.mem_nhds v] with z l
  by_cases h : z = 0
  · simp [treeNumerator,h,r]
  rw [treeNumerator,ite_eq_right h]
  exact (d (j ⟨l,h⟩)).symm

public lemma tree_parts (d : i ≤ n) :
    Parts (candidates (n+1)) 0 (fun c ↦ c^i * treeMass (n+1) c)
      (fun a z ↦ (a+z)^i * treeNumerator (n+1) a z) where
  off _ l := (analyticAt_id.fun_pow _).fun_mul (tree_off l)
  local_analytic _ m := ((analyticAt_const.fun_add analyticAt_id).fun_pow _).fun_mul
    (numerator_at m)
  eqn _ _ _ l := by rw [treeNumerator,ite_eq_right l]; ring
  far := tree_decays d

public theorem tree_cauchy (b : c ∉ candidates (n+1)) :
    treeMass (n+1) c = - ∑ a ∈ candidates (n+1), treeWeight (n+1) a / (c-a) := by
  have d := (tree_parts (Nat.zero_le n)).reconstruction b
  simpa [MandelbrotArea.coeff,treeNumerator,div_eq_mul_inv,Finset.sum_neg_distrib] using d

public theorem tree_moments (d : i ≤ n) :
    (∑ a ∈ candidates (n+1), a^i * treeWeight (n+1) a) =
      if i = n then -1/(-2:ℂ)^(n+1) else 0 := by
  have t := (tree_parts d).sum_residues
  simp only [← mul_assoc,← pow_succ'] at t
  simp [MandelbrotArea.coeff,treeNumerator] at t
  split
  · next h =>
    subst i
    have k := tendsto_nhds_unique t (tree_limit _)
    rw [neg_div]
    exact neg_eq_iff_eq_neg.mp k
  · next h => simpa using tendsto_nhds_unique t (tree_decays (by omega))

end
end MandelbrotArea.Periods.Susceptibility
