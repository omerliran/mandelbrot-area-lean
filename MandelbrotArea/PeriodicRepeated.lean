module

public import MandelbrotArea.PeriodicOrders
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Cost of all repetitions of an exact cycle

When the multiplier is L, summing the absolute values of the trace
contributions costs at most 1/(|L|-1)^2 per periodic point.
-/

open Set Filter Function Metric Polynomial
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


@[expose] public def traceCost (c : ℂ) (j : ℕ) (z : ℂ) :=
  ‖(mulAt c z (j+1)*(mulAt c z (j+1)-1))⁻¹‖

public lemma cycle_cost (h : 1 < ‖w‖) (k : ℕ) :
    ‖(w^(k+1)*(w^(k+1)-1))⁻¹‖ ≤ (‖w‖ - 1)⁻¹ * (‖w‖⁻¹)^(k+1) := by
  have a : ‖w‖ ≤ ‖w‖^(k+1) :=
    le_self_pow₀ h.le (Nat.succ_ne_zero k)
  have e := norm_sub_norm_le (w^(k+1)) 1
  rw [norm_pow,norm_one] at e
  rw [norm_inv,norm_mul,norm_pow,mul_inv,← inv_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (sub_pos.mpr h) (by linarith)) (by positivity)

public lemma geometric_cost (h : 1 < ‖w‖) (I : Finset ℕ) :
    (∑ k ∈ I, ‖(w^(k+1)*(w^(k+1)-1))⁻¹‖) ≤ ((‖w‖-1)⁻¹)^2 := by
  have t := zero_lt_one.trans h
  have a : 0 ≤ ‖w‖⁻¹ := by positivity
  have p := inv_lt_one_of_one_lt₀ h
  have k := (summable_geometric_of_lt_one a p).sum_le_tsum I (fun _ _ ↦ by positivity)
  rw [tsum_geometric_of_lt_one a p] at k
  have v := Finset.sum_le_sum (s:=I) fun i _ ↦ cycle_cost h i
  simp_rw [pow_succ,← mul_assoc] at v
  rw [← Finset.sum_mul,← Finset.mul_sum] at v
  have b := sub_pos.mpr h
  apply v.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k (by positivity)) a).trans
  have q : 1-‖w‖⁻¹ = (‖w‖-1) / ‖w‖ := by field_simp
  rw [q,inv_div]
  field_simp
  exact le_rfl

public theorem repeated (s : Repelling c) (p : 0 < m) (v : z ∈ exactPoints c m) (n : ℕ) :
    (∑ j ∈ Finset.range n, if z ∈ fixed c (j+1) then traceCost c j z else 0)
    ≤ ((‖mulAt c z m‖-1)⁻¹)^2 := by
  rw [← Finset.sum_filter]
  let I := (Finset.range n).filter (fun j ↦ z ∈ fixed c (j+1))
  have u : ∀ j ∈ I, ∃ k : ℕ, j+1 = m*(k+1) := by
    intro j t
    have y : IsPeriodicPt (quad c) (j+1) z :=
      (fixed_iff (Nat.succ_pos j)).mp (Finset.mem_filter.mp t).2
    obtain ⟨k,a⟩ := y.minimalPeriod_dvd
    rw [(exact_iff p).mp v] at a
    cases k with
    | zero => simp at a
    | succ k => exact ⟨k,a⟩
  let f := fun j : ℕ ↦ (j+1)/m-1
  have e (j) (t : j ∈ I) : j+1 = m*(f j+1) := by
    obtain ⟨k,b⟩ := u j t
    unfold f
    rw [b,Nat.mul_div_cancel_left _ p,Nat.add_sub_cancel]
  have d : InjOn f I := by
    intro i a j b k
    exact Nat.succ.inj ((e _ a).trans (by rw [k]; exact (e _ b).symm))
  have x := geometric_cost (repels s p (exact_fixed v)) (I.image f)
  rw [Finset.sum_image d] at x
  refine le_trans (le_of_eq (Finset.sum_congr (show _ = I from rfl) ?_)) x
  intro j t
  unfold traceCost
  rw [e j t, NeutralCycle.weight_pow (show point c z m = z from (fixed_iff p).mp (exact_fixed v))]

@[expose] public def costRow (c : ℂ) (m : ℕ) :=
  ∑ z ∈ exactPoints c m, ((‖mulAt c z m‖-1)⁻¹)^2

public theorem trace_cost (s : Repelling c) (n : ℕ) :
    (∑ j ∈ Finset.range n, ‖trace (j+1) c‖) ≤
      ∑ i ∈ Finset.range n, costRow c (i+1) := by
  refine le_trans (b := ∑ j ∈ Finset.range n, ∑ z ∈ fixed c (j+1), traceCost c j z)
    (Finset.sum_le_sum ?_) ?_
  · intro j _
    rw [weighted_trace s,norm_neg]
    exact norm_sum_le _ _
  rw [regroup]
  exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ t ↦ repeated s (Nat.succ_pos _) t _

end
end MandelbrotArea.Periods.Susceptibility
