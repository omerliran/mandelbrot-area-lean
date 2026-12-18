module

public import MandelbrotArea.SmoothStep
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact interpolation by two staggered plateaus

On a middle interval the two neighboring samples give the cumulative
mass. A second decoder works near the endpoints. Their answers agree
throughout their overlap, so a continuous blend is exact.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.ArithmeticTerm
noncomputable section

@[expose] public def blend (x : ℝ) := min 1 (max 0 (8*|triangle x|-1))

@[expose] public def step (F : ℝ → ℝ) (j x : ℝ) :=
  F j + (F (j+1)-F j) * transition (x-j)

@[expose] public def interp (F : ℝ → ℝ) (x : ℝ) :=
  blend x * step F (plateau 8 x) x + (1-blend x) * F (plateau 8 (x+1/2))

public lemma Elementary.eight : Elementary (fun _ ↦ 8) :=
  (four.add four).congr (fun _ ↦ by norm_num)

public lemma Elementary.interp_of {F} (h : Elementary F) : Elementary (interp F) := by
  have d : Elementary blend := one.inf (zero.sup ((eight.mul input.tri.abs).sub one))
  have j := eight.level input
  have k := h.comp j
  have u := k.add (((h.comp (j.add one)).sub k).mul (transition_elementary.comp (input.sub j)))
  exact (d.mul u).add ((one.sub d).mul (h.comp (eight.level (input.add half))))

variable {u : ℝ}

private lemma blend_eq (n : ℕ) (l : 0 ≤ u) (r : u ≤ 1) :
    blend (n+u) = min 1 (max 0 (8*min u (1-u)-1)) := by
  rw [blend,add_comm (n:ℝ),shift,tent l r,abs_mul,abs_neg_one_pow,one_mul,
    abs_of_nonneg (le_min l (by linarith))]

private lemma center (n : ℕ) (l : 0 ≤ u) (r : u ≤ 1) (F : ℝ → ℝ) :
    blend (n+u) * step F (plateau 8 (n+u)) (n+u) =
    blend (n+u) * step F n (n+u) := by
  rw [blend_eq n l r]
  rcases le_or_gt (8*min u (1-u)-1) 0 with p|p
  · rw [max_eq_left p,min_eq_right zero_le_one,zero_mul,zero_mul]
  have a := min_le_left u (1-u)
  have b := min_le_right u (1-u)
  rw [plateau_eq (by norm_num) (by linarith) (by linarith)]

private lemma edge (n : ℕ) (l : 0 ≤ u) (r : u ≤ 1) (F : ℝ → ℝ) :
    (1-blend (n+u)) * F (plateau 8 (n+u+1/2)) = (1-blend (n+u)) * step F n (n+u) := by
  rw [blend_eq n l r]
  rcases le_or_gt (1/4) (min u (1-u)) with p|p
  · rw [min_eq_left (show 1 ≤ max 0 (8*min u (1-u)-1) from
      le_trans (by linarith) (le_max_right _ _)),sub_self,zero_mul,zero_mul]
  rw [step,add_sub_cancel_left]
  rcases min_lt_iff.mp p with a|a
  · rw [add_assoc,plateau_eq (by norm_num) (by linarith) (by linarith),transition_lo a.le]
    ring
  · rw [show (n:ℝ)+u+1/2 = ↑(n+1:ℕ)+(u-1/2) by push_cast; ring,
      plateau_eq (by norm_num) (by linarith) (by linarith),transition_hi (by linarith),Nat.cast_succ]
    ring

public theorem interp_eq (F : ℝ → ℝ) (n : ℕ) (l : 0 ≤ u) (r : u ≤ 1) :
    interp F (n+u) = F n + (F (n+1)-F n) * transition u := by
  rw [interp,center n l r,edge n l r,step,add_sub_cancel_left]
  ring

public theorem interp_nat (F : ℝ → ℝ) (n : ℕ) : interp F n = F n := by
  have e := interp_eq F n (u := 0) le_rfl zero_le_one
  rwa [add_zero,transition_lo (x := 0) (by norm_num),mul_zero,add_zero] at e

end
end MandelbrotArea.ArithmeticTerm
