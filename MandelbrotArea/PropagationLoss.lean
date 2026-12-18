module

public import MandelbrotArea.FactorCosts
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
# A two-scale bound for the real part

With an outer allowance proportional to degree, the price of a
fixed positive growth rate at a nearby point is a comparable
allowance on every smaller fixed disk.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

public theorem real_propagation (x : ℂ) (p : 0 < r) (l : r ≤ R) (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : ℂ → ℂ, ∀ A B : ℝ, 0 < A → 0 < B →
      AnalyticOnNhd ℂ f (ball x R) → (∀ z ∈ ball x R, (f z).re - (f x).re ≤ A) →
      (∀ z ∈ ball x r, (f z).re - (f x).re ≤ B) → ∀ z ∈ ball x (R/8),
      (f z).re - (f x).re ≤ 2*A / 2^j + K*B := by
  obtain ⟨K,v,h⟩ := propagation x (half_pos p) (div_le_div_of_nonneg_right l
    (by norm_num : (0:ℝ) ≤ 2)) j
  refine ⟨2*K,by positivity,fun f A B a b u d e z m ↦ ?_⟩
  let g := fun w ↦ f w - f x
  have y : AnalyticOnNhd ℂ g (ball x R) := u.fun_sub analyticOnNhd_const
  have t := p.trans_le l
  have q : g x = 0 := sub_self _
  have k := h g (2*A) (2*B) (by positivity) (by positivity)
    (y.mono (ball_subset_ball (half_le_self t.le)))
    (fun w hw ↦ from_real t a y q (by simpa only [g,Complex.sub_re]) hw)
    (fun w hw ↦ from_real p b (y.mono (ball_subset_ball l)) q
      (by simpa only [g,Complex.sub_re]) hw) z (by rwa [show R/2/4=R/8 by ring])
  rw [← Complex.sub_re]
  exact (Complex.re_le_norm _).trans (k.trans_eq (by ring))

public theorem expense (x : ℂ) (p : 0 < r) (l : r ≤ R) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : ℂ → ℂ, ∀ B : ℝ, 0 < B → ∀ n : ℕ,
      AnalyticOnNhd ℂ f (ball x R) →
      (∀ z ∈ ball x R, (f z).re - (f x).re ≤ 5*2^(n+m)+B) →
      (∀ z ∈ ball x r, (f z).re - (f x).re ≤ B) → ∀ z ∈ ball x (R/8),
      2^n ≤ (f z).re - (f x).re + B → 2^(n+m) ≤ K*B := by
  obtain ⟨K,v,h⟩ := real_propagation x p l (m+5)
  refine ⟨2^m*(6+2*K),by positivity,fun f B b n a u e z t y ↦ ?_⟩
  have d := h _ _ _ (by positivity : 0 < (5:ℝ)*2^(n+m)+B) b a u e z t
  have q : 1 ≤ (2:ℝ)^(m+5) := one_le_pow₀ (by norm_num)
  have w : 2*B/2^(m+5) ≤ 2*B := div_le_self (by positivity) q
  have g : 2*((5:ℝ)*2^(n+m)+B)/2^(m+5) = 10*2^n/32 + 2*B/2^(m+5) := by
    rw [pow_add,pow_add]
    field_simp
    ring
  have s : (2:ℝ)^n ≤ (6+2*K)*B := by linarith [show 0 ≤ (2:ℝ)^n by positivity]
  rw [Nat.add_comm,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left s (by positivity)

end
end MandelbrotArea.Periods.CenterCount
