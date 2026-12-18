module

public import MandelbrotArea.SparseStep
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
# A radial difference operator that erases one exponent

The operator preserves the selected monomial and removes one other
power. It acts on the continuation and on polynomial approximations
with the same loss of norm.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Fabry
noncomputable section

variable {ξ z a : ℂ} {s : Finset ℕ} {ε δ r h B M R : ℝ} {n j C : ℕ}
variable {f : ℂ → ℂ} {b : ℕ → ℂ} {L : ℕ} {u : ℝ}

@[expose] public def cut (u : ℝ) (n j : ℕ) (f : ℂ → ℂ) (z : ℂ) :=
  (f (u*z) - (u:ℂ)^j*f z) / ((u:ℂ)^n - (u:ℂ)^j)

@[expose] public def adjust (u : ℝ) (n j : ℕ) (b : ℕ → ℂ) (l : ℕ) :=
  b l * ((u:ℂ)^l - (u:ℂ)^j) / ((u:ℂ)^n - (u:ℂ)^j)

public lemma cut_sub (u : ℝ) (n j : ℕ) (f g : ℂ → ℂ) (z : ℂ) :
    cut u n j (f-g) z = cut u n j f z - cut u n j g z := by
  simp only [cut,Pi.sub_apply,← sub_div]
  ring

public lemma cut_bound (p : 0 ≤ u) (y : u ≤ 1)
    (g : ‖f z‖ ≤ B) (d : ‖f (u*z)‖ ≤ B) :
    ‖cut u n j f z‖ ≤ toll u n j * B := by
  unfold cut toll
  rw [norm_div,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg p j)]
  linarith [mul_le_of_le_one_left (norm_nonneg (f z)) (pow_le_one₀ p y (n:=j))]

public lemma contract (w : ‖ξ‖ = 1) (p : 0 ≤ u) (y : u ≤ 1) (m : z ∈ ball ξ r) :
    z ∈ ball ξ (r+(1-u)) ∧ (u:ℂ)*z ∈ ball ξ (r+(1-u)) := by
  have d := mem_ball.mp m
  have l : dist ((u:ℂ)*z) ((u:ℂ)*ξ) ≤ dist z ξ := by
    rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg p]
    exact mul_le_of_le_one_left (norm_nonneg _) y
  have t : dist ((u:ℂ)*ξ) ξ = 1-u := by
    rw [dist_eq_norm,← sub_one_mul,norm_mul,w,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr y)]
  exact ⟨mem_ball.mpr (by linarith),mem_ball.mpr
    (by linarith [dist_triangle ((u:ℂ)*z) ((u:ℂ)*ξ) ξ])⟩

@[expose] public def block (b : ℕ → ℂ) (n : ℕ) (s : Finset ℕ) (z : ℂ) :=
  b n * z^n + ∑ i ∈ s, b i * z^i

public lemma keep (p : 0 < u) (y : u < 1) (e : j ≠ n) (b : ℕ → ℂ) :
    adjust u n j b n = b n := by
  have d : (u:ℂ)^n - (u:ℂ)^j ≠ 0 := sub_ne_zero.mpr (by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Ne,Complex.ofReal_inj]
    exact (pow_right_strictAnti₀ p y).injective.ne e.symm)
  exact mul_div_cancel_right₀ _ d

public lemma cut_block (u : ℝ) (n : ℕ) (g : j ∉ s)
    (b : ℕ → ℂ) (z : ℂ) :
    cut u n j (block b n (insert j s)) z = block (adjust u n j b) n s z := by
  unfold cut block adjust
  rw [Finset.sum_insert g,Finset.sum_insert g]
  simp only [mul_pow,div_mul_eq_mul_div,← Finset.sum_div,← add_div]
  congr 1
  rw [mul_add,mul_add,Finset.mul_sum]
  simp_rw [show ∀ i, b i * ((u:ℂ)^i - (u:ℂ)^j) * z^i =
    b i * ((u:ℂ)^i * z^i) - (u:ℂ)^j * (b i * z^i) from fun _ ↦ by ring,
    Finset.sum_sub_distrib]
  ring

end
end MandelbrotArea.Fabry
