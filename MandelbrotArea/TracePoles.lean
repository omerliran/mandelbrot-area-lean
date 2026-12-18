module

public import MandelbrotArea.TraceInfinity
public import MandelbrotArea.TraceEnergy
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
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The finite set of candidate poles, and polynomial tests of the trace
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Bornology CenterCount

@[expose] public def candidates (n : ℕ) :=
  (Finset.range n).biUnion fun i ↦ params i 0

public lemma candidate_iff : a ∈ candidates n ↔ ∃ j < n, critical j a = 0 := by
  simp only [candidates,Finset.mem_biUnion,Finset.mem_range,mem (Nat.zero_le _),at_zero]

public lemma outside_analytic (b : c ∉ candidates n) : AnalyticAt ℂ (trace n) c := by
  have v : ∀ i < n, critical i c ≠ 0 :=
    fun i l t ↦ b (candidate_iff.mpr ⟨i,l,t⟩)
  have a (j) (l : j ≤ n) : AnalyticAt ℂ (fun z ↦ (dyn z j)⁻¹) c := by
    have h : AnalyticAt ℂ (fun z ↦ dyn z j) c := by
      induction j with
      | zero => exact analyticAt_const
      | succ i ih =>
        simp only [dyn_succ]
        exact (analyticAt_const.fun_mul ((critical_entire i).analyticAt _)).fun_mul
          (ih (by omega))
    exact h.fun_inv (dyn_before_return fun i m ↦ v _ (m.trans_le l))
  suffices ∀ j ≤ n, AnalyticAt ℂ (trace j) c from this n le_rfl
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro d
    conv => arg 2; ext z; rw [trace_rec]
    apply (analyticAt_const.fun_mul (a _ d)).fun_sub
    apply Finset.analyticAt_fun_sum
    intro i m
    exact (ih i (Finset.mem_range.mp m) (by have := Finset.mem_range.mp m; omega)).fun_mul
      (a _ (by omega))

public lemma trace_parts (d : i ≤ n) :
    Parts (candidates (n+1)) n (fun c ↦ c^i * trace (n+1) c)
      (fun a z ↦ (a+z)^i * numerator (n+1) a z) where
  off _ l := (analyticAt_id.fun_pow _).fun_mul (outside_analytic l)
  local_analytic _ _ := ((analyticAt_const.fun_add analyticAt_id).fun_pow _).fun_mul
    (numerator_analytic _ _)
  eqn _ _ _ l := by rw [numerator_off _ _ l]; ring
  far := decays d

public lemma plain_parts (n : ℕ) :
    Parts (candidates (n+1)) n (trace (n+1)) (numerator (n+1)) := by
  simpa only [pow_zero,one_mul] using trace_parts (Nat.zero_le n)

public lemma values (b : c ∉ candidates (n+1)) :
    trace (n+1) c = ∑ a ∈ candidates (n+1), tested n a (fun z ↦ (c-z)⁻¹) := by
  rw [(plain_parts n).reconstruction b]
  simp only [tested,sub_add_eq_sub_sub]

public lemma moments (d : i ≤ n) :
    (∑ a ∈ candidates (n+1), tested n a (· ^ i)) =
      if i = n then -1/(-2:ℂ)^(n+1) else 0 := by
  have a := (trace_parts d).sum_residues
  simp only [← mul_assoc,← pow_succ'] at a
  have e (z : ℂ) : tested n z (· ^ i) =
      coeff (fun t ↦ (z+t)^i * numerator (n+1) z t) n :=
    by apply coeff_congr; exact Eventually.of_forall fun _ ↦ mul_comm _ _
  simp only [e]
  split
  · next h => subst i; exact tendsto_nhds_unique a (trace_limit _)
  · next h => exact tendsto_nhds_unique a (decays (by omega))

end
end MandelbrotArea.Periods.Susceptibility
