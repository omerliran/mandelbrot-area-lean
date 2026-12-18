module

public import MandelbrotArea.TraceComponents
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Summing inverse multiplier branches over all periods dividing the index
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


@[expose] public def kernel (n : ℕ) (a : ↑centers) (f : ℂ → ℂ) : ℂ :=
  (duration a:ℂ) * coeff (fun z ↦ f ((inverseBranch a).g z) * deriv (inverseBranch a).g z)
    ((n+1)/duration a - 1)

public lemma assemble (b : ∀ z ∈ candidates (n+1), AnalyticAt ℂ f z) :
    (∑ z ∈ candidates (n+1), tested n z f) = ∑ a ∈ roots n, kernel n a f := by
  rw [tests_supported b]
  exact Finset.sum_congr rfl fun a t ↦ tested_root a t (b _ (root_candidate t))

public theorem cauchy_trace (b : c ∉ candidates (n+1)) :
    trace (n+1) c = ∑ a ∈ roots n, kernel n a (fun z ↦ (c-z)⁻¹) := by
  rw [values b,assemble]
  exact fun z v ↦ (analyticAt_const.sub analyticAt_id).inv
    (sub_ne_zero.mpr (show c ≠ z from fun t ↦ b (t.symm ▸ v)))

public lemma powers (h : AnalyticAt ℂ g 0) (i k : ℕ) :
    (i+1:ℂ) * coeff (fun z ↦ g z ^ i * deriv g z) k =
      (k+1:ℂ) * coeff (fun z ↦ g z ^ (i+1)) (k+1) := by
  rw [← Reversion.diff,← Reversion.scale (H:=fun z ↦ g z ^ i * deriv g z) ((h.pow i).mul h.deriv)]
  apply coeff_congr
  filter_upwards [h.eventually_analyticAt] with z p
  rw [deriv_fun_pow (p.differentiableAt),Nat.add_sub_cancel,mul_assoc]
  push_cast
  rfl

public lemma power_kernel {a : ↑centers} (t : a ∈ roots n) (i : ℕ) :
    (i+1:ℂ) * kernel n a (· ^ i) = (n+1:ℂ) *
      coeff (fun z ↦ (inverseBranch a).g z ^ (i+1)) ((n+1)/duration a) := by
  let u := inverseBranch a
  have h := powers (u.analytic _ (mem_ball_self u.pos)) i ((n+1)/duration a - 1)
  rw [← Nat.cast_succ ((n+1)/duration a-1),Nat.succ_eq_add_one,Nat.sub_add_cancel (root_positive t)] at h
  unfold u at h
  rw [kernel,mul_left_comm,h,← mul_assoc,← Nat.cast_mul,root_eq t,Nat.cast_succ]

public theorem power_trace (d : i ≤ n) :
    (∑ a ∈ roots n, coeff (fun z ↦ (inverseBranch a).g z ^ (i+1)) ((n+1)/duration a)) =
      if i = n then -1/(-2:ℂ)^(n+1) else 0 := by
  have y := moments d
  rw [assemble (f:=fun z ↦ z^i) (fun _ _ ↦ analyticAt_id.pow i)] at y
  apply mul_left_cancel₀ (show (n+1:ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
  rw [Finset.mul_sum,Finset.sum_congr rfl (fun a t ↦ (power_kernel t i).symm),
    ← Finset.mul_sum,y]
  split
  · next l => rw [l]
  · simp

end
end MandelbrotArea.Periods.Susceptibility
