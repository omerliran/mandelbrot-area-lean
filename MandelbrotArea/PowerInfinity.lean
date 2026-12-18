module

public import MandelbrotArea.PowerContinuation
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
# Inverse multiplier power sums vanish at infinity

Every point of a periodic orbit has modulus greater than B whenever
the parameter has modulus greater than 2B² and B is at least two.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Bornology

variable {B : ℝ}

public lemma far_cycle (p : 0 < m) (b : 2 ≤ B) (v : 2*B^2 < ‖c‖)
    (t : IsPeriodicPt (quad c) m z) : B < ‖z‖ := by
  by_contra! l
  have r := norm_sub_norm_le c (-(z^2))
  rw [norm_neg,norm_pow,sub_neg_eq_add,add_comm c] at r
  have u (n : ℕ) : ‖c‖/2 ≤ ‖(quad c)^[n+1] z‖ := by
    induction n with
    | zero =>
      change ‖c‖/2 ≤ ‖z^2+c‖
      nlinarith [norm_nonneg z]
    | succ n ih =>
      rw [iterate_succ_apply']
      have e := norm_sub_norm_le (((quad c)^[n+1] z)^2) (-c)
      rw [norm_pow,norm_neg,sub_neg_eq_add] at e
      have r : 3 ≤ ‖(quad c)^[n+1] z‖ := by nlinarith
      have d := mul_le_mul_of_nonneg_right r (norm_nonneg ((quad c)^[n+1] z))
      exact le_trans (by linarith : ‖c‖/2 ≤ ‖(quad c)^[n+1] z‖^2-‖c‖) e
  have d := u (m-1)
  rw [Nat.sub_add_cancel p,t.eq] at d
  nlinarith

public lemma far_multiplier (p : 0 < m) (b : 2 ≤ B) (v : 2*B^2 < ‖c‖)
    (t : z ∈ fixed c m) : B^m ≤ ‖mulAt c z m‖ := by
  have h : IsPeriodicPt (quad c) m z := (fixed_iff p).mp t
  suffices ∀ i, B^i ≤ ‖mulAt c z i‖ from this m
  intro i
  induction i with
  | zero => simp [mulAt,orbit]
  | succ i ih =>
    have l : B < ‖point c z i‖ := far_cycle p b v (h.apply_iterate i)
    rw [pow_succ',mulAt_step,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    exact mul_le_mul (by linarith) ih (pow_nonneg (by linarith) _) (by positivity)

public lemma power_bound (p : 0 < m) (d : 0 < B)
    (u : ∀ z ∈ fixed c m, B ≤ ‖mulAt c z m‖) (k : ℕ) :
    ‖powerTrace m k c‖ ≤ 2^m * (B⁻¹)^k := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ fixed c m, (B⁻¹)^k := by
      apply Finset.sum_le_sum
      intro z t
      rw [norm_pow,norm_inv]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ d (u _ t)) _
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_max c p) (by positivity)

public theorem power_decay (p : 0 < m) (u : 0 < k) :
    Tendsto (powerTrace m k) (cobounded ℂ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  let B := max 2 (2^m / ε + 1)
  have b : 2 ≤ B := le_max_left _ _
  have d : 0 < B := by linarith
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (2*B^2))]
    with c v
  rw [dist_zero_right]
  have l : B ≤ B^m := le_self_pow₀ (by linarith) p.ne'
  have i := power_bound (c:=c) p d (fun _ t ↦ l.trans (far_multiplier p b v t)) k
  refine i.trans_lt ((mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (inv_nonneg.mpr d.le) (inv_le_one_of_one_le₀ (by linarith)) u.ne')
      (by positivity : (0:ℝ) ≤ 2^m)).trans_lt ?_)
  rw [← div_eq_mul_inv,div_lt_iff₀ d,mul_comm ε,← div_lt_iff₀ e]
  exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)

end
end MandelbrotArea.Periods.Susceptibility
