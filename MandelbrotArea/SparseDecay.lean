module

public import MandelbrotArea.SparseSupport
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
# Exponential decay forced by continuation at one unit point

The third of the available exponent lost to filtering can be made
arbitrarily small by decreasing the density threshold.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Fabry
noncomputable section

variable {ξ z a : ℂ} {s : Finset ℕ} {ε δ r h B M R : ℝ} {n j C : ℕ}
variable {f : ℂ → ℂ} {b : ℕ → ℂ} {L : ℕ} {u : ℝ}

public lemma contraction_radius (p : 0 < h) (c : 0 < C) (u : 0 < n)
    (d : (s.card:ℝ) ≤ h*n) :
    13*h+s.card*(1-step (C*n)) ≤ 14*h := by
  have w : (C:ℝ) ≥ 1 := by exact_mod_cast c
  have e : 1-step (C*n) = 1/(2*((C*n:ℕ):ℝ)) := by rw [step]; ring
  have l : s.card * (1-step (C*n)) ≤ h := by
    rw [e,mul_one_div,div_le_iff₀ (by positivity)]
    push_cast
    exact d.trans (by nlinarith [mul_le_mul_of_nonneg_left w (show 0 ≤ h*n by positivity)])
  linarith

public lemma consequence (w : ‖ξ‖ = 1) (p : 0 < h) (y : 13*h ≤ 1)
    (c : 0 < C) (l : (1-h/2)^C ≤ 1/13) (q : 0 < M)
    (o : ∀ i, ‖b i‖ ≤ M)
    (g : ∀ n L : ℕ, n ≤ L → ∀ r : ℝ, r ≤ 14*h →
        Approx f ξ r M L b n (neighbors b n L))
    (v : 0 < ε) (u : 0 < n)
    (d : ((neighbors b n (C*n)).card:ℝ) ≤ h*n)
    (a : ((neighbors b n (C*n)).card:ℝ)*(8*C/ε) ≤ ε*n) :
    ‖b n‖ * (1+h)^n ≤ 4*M*Real.exp (3*ε*n) := by
  have k := g n (C*n) (by nlinarith) _ (contraction_radius p c u d)
  have e : n ∉ neighbors b n (C*n) := fun t ↦ (mem_neighbors.mp t).1 rfl
  have t := cost u c v (fun j hj ↦ (mem_neighbors.mp hj).2.1) e a
  obtain ⟨l₁,l₂,_⟩ := step_bounds (Nat.mul_pos c u)
  obtain ⟨G,b',z,r⟩ := isolate w l₁ l₂ e k
  have m := propagate w p y l r
  rw [z] at m
  have a₁ := mul_le_mul_of_nonneg_right t q.le
  have a₂ := mul_le_mul_of_nonneg_left
    (Real.one_le_exp (by positivity : 0 ≤ 3*ε*n)) q.le
  linarith [o n]

public theorem exponential (w : ‖ξ‖ = 1) (t : Summable (fun j ↦ ‖b j‖))
    (d : Discrete b) (v : Through (series b) ξ) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ᶠ n in atTop, ‖b n‖ * Real.exp (ε*n) ≤ K := by
  obtain ⟨h,M,p,y,q,o,f,g⟩ := window v t
  obtain ⟨C,l⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/13)
    (show 1-h/2 < 1 by linarith)
  have c : 0 < C := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,pow_zero] at l
    norm_num at l
  let ε := Real.log (1+h) / 4
  have a : 0 < ε := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have e : 0 < 8*(C:ℝ)/ε := by positivity
  refine ⟨ε,4*M,a,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,sparse t d p c,sparse t d (div_pos a e) c]
    with n u m i
  rw [div_mul_eq_mul_div,le_div_iff₀ e] at i
  have j := consequence w p y c l.le q o g a u m i
  have z : (1+h)^n = Real.exp (ε*n) * Real.exp (3*ε*n) := by
    rw [← Real.exp_add,show ε*n+3*ε*n = (n:ℝ)*Real.log (1+h) by unfold ε; ring,
      Real.exp_nat_mul,Real.exp_log (by linarith)]
  rw [z,← mul_assoc] at j
  exact le_of_mul_le_mul_right j (Real.exp_pos _)

end
end MandelbrotArea.Fabry
