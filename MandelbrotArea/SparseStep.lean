module

public import MandelbrotArea.SparseProducts
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A small radial contraction separates all low powers

The step 1/(2L) keeps the first L powers above one half.
Consequently two powers are separated in proportion to the
distance of their exponents.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Fabry
noncomputable section

variable {ξ z a : ℂ} {s : Finset ℕ} {ε δ r h B M R : ℝ} {n j C : ℕ}

@[expose] public def step (n : ℕ) : ℝ := 1 - 1/(2*n)

@[expose] public def toll (r : ℝ) (n j : ℕ) := 2 / |r^n - r^j|

public theorem step_bounds (p : 0 < n) : 0 < step n ∧ step n < 1 ∧ 1/2 ≤ step n ^ n := by
  have g : (1:ℝ) ≤ n := by exact_mod_cast p
  have u : (1:ℝ)/(2*n) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨sub_pos.mpr u,sub_lt_self _ (by positivity),?_⟩
  rw [step,sub_eq_add_neg]
  refine le_trans (le_of_eq ?_) (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -(1/(2*n))) n)
  field_simp
  ring

public lemma step_difference (p : 0 < C) (a : n ≤ j) (l : j ≤ C) :
    ((j:ℝ)-n) / (4*C) ≤ step C ^ n - step C ^ j := by
  obtain ⟨q,y,b⟩ := step_bounds p
  induction j,a using Nat.le_induction with
  | base => simp
  | succ j a ih =>
    have t := ih (by omega)
    have v := b.trans (pow_le_pow_of_le_one q.le y.le (show j ≤ C by omega))
    have w : (1:ℝ)/(4*C) ≤ step C ^ j - step C ^ (j+1) := by
      rw [pow_succ,show step C ^ j - step C ^ j * step C = step C ^ j * (1/(2*C)) by
        unfold step; ring]
      exact (show (1:ℝ)/(4*C) = 1/2 * (1/(2*C)) by ring).trans_le
        (mul_le_mul_of_nonneg_right v (by positivity))
    push_cast
    rw [add_sub_right_comm,add_div]
    linarith

public theorem toll_le (p : 0 < C) (a : n ≤ C) (b : j ≤ C) (e : j ≠ n) :
    toll (step C) n j ≤ 8*C / |(j:ℝ)-n| := by
  have g : |(j:ℝ)-n| / (4*C) ≤ |step C ^ n - step C ^ j| := by
    rcases lt_or_gt_of_ne e with l|l
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast l.le)),abs_sub_comm]
      exact (step_difference p l.le a).trans (le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast l.le))]
      exact (step_difference p l.le b).trans (le_abs_self _)
  have v : 0 < |(j:ℝ)-n| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast e))
  rw [toll]
  exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) g).trans_eq
    (by rw [div_div_eq_mul_div]; ring)

public theorem cost (p : 0 < n) (c : 0 < C) (v : 0 < ε)
    (l : ∀ j ∈ s, j ≤ C*n) (e : n ∉ s)
    (a : (s.card:ℝ)*(8*C/ε) ≤ ε*n) :
    (∏ j ∈ s, toll (step (C*n)) n j) ≤ Real.exp (3*ε*n) := by
  have g : (8*(C:ℝ)/ε)^s.card ≤ Real.exp (ε*n) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr a)
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (8*C/ε)]) _
  have u := two_sides (show 0 ≤ ε*n by positivity) e
  have y : n ≤ C*n := by nlinarith
  calc
    _ ≤ ∏ j ∈ s, (8*C/ε)*(ε*n/|(j:ℝ)-n|) := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ by unfold toll; positivity) (fun i hi ↦ ?_)
      refine (toll_le (by positivity) y (l i hi) (fun k ↦ e (k ▸ hi))).trans_eq ?_
      push_cast
      field_simp
    _ ≤ Real.exp (ε*n) * Real.exp (2*(ε*n)) := by
      rw [Finset.prod_mul_distrib,Finset.prod_const]
      exact mul_le_mul g u (Finset.prod_nonneg (fun _ _ ↦ by positivity)) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end
end MandelbrotArea.Fabry
