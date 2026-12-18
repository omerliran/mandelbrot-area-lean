module

public import MandelbrotArea.SingleDigit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Simultaneous approximation in finitely many coordinates
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

variable {α : Type} [Fintype α] {l : ℕ} {D A : α → ℕ}

@[expose] public def argument (l : ℕ) (D A : α → ℕ) (n : ℕ) :=
  (base l n:ℝ) + ∑ i, digit l (A i) (D i) n

public lemma argument_near (p : 0 < l) (b : ∀ i, d ≤ D i) (A : α → ℕ) :
    Near (base l) (argument l D A) d := by
  refine ⟨base_one p,fun n ↦ le_add_of_nonneg_right ?_,base_limit p,?_⟩
  · exact Finset.sum_nonneg fun _ _ ↦ by unfold digit;positivity
  have t := tendsto_finsetSum Finset.univ (fun i _ ↦ lower_digit p (b i) (A i))
  simp only [Finset.sum_const_zero] at t
  exact t.congr fun _ ↦ by rw [argument,add_sub_cancel_left,Finset.mul_sum]

public lemma other_digit (p : 0 < l) (v : (d+2 ≤ e) ∨ e < d) (b : ℕ) :
    Tendsto (fun n ↦ (base l n:ℝ) * ((scale e:ℝ)*(base l n:ℝ)^e * digit l b d n -
      carry l b d e n)) atTop (𝓝 0) := by
  rcases v with h|h
  · simp only [earlier p h,sub_self,mul_zero]
    exact tendsto_const_nhds
  have g := (lower_digit p (show e+1 ≤ d by omega) b).const_mul (scale e:ℝ)
  rw [mul_zero] at g
  exact g.congr fun n ↦ by
    rw [carry,ite_eq_right h.not_gt,Nat.cast_zero,pow_succ]
    ring

public lemma argument_tuned (p : 0 < l) (b : ∀ i, d ≤ D i) (a : ∀ i, D i + 1 ≤ 2*d)
    (g : ∀ i j, j ≠ i → D j+2 ≤ D i ∨ D i < D j) (A : α → ℕ) (i : α) :
    Tuned (base l) (argument l D A) (D i + 1) ((scale (D i):ℝ)*A i/l) := by
  classical
  apply (argument_near p b A).tuned (a i) (K:=fun n ↦ ∑ j, carry l (A j) (D j) (D i) n)
  let F (j : α) (n : ℕ) := (base l n:ℝ) *
    ((scale (D i):ℝ)*(base l n:ℝ)^(D i) * digit l (A j) (D j) n -
      carry l (A j) (D j) (D i) n)
  let X := (scale (D i):ℝ)*A i/l
  have u (j) (_ : j ∈ (Finset.univ : Finset α)) :
      Tendsto (F j) atTop (𝓝 (if i = j then X else 0)) := by
    by_cases e : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact tendsto_const_nhds.congr fun n ↦ (current p _ _ n).symm
    rw [ite_eq_right e]
    exact other_digit p (g i j (Ne.symm e)) (A j)
  have t := tendsto_finsetSum Finset.univ u
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ i)] at t
  exact t.congr fun n ↦ by
    rw [argument,add_sub_cancel_left,Nat.cast_sum,Finset.mul_sum,
      ← Finset.sum_sub_distrib,Finset.mul_sum]

end Single

end
end MandelbrotArea.Sharp
