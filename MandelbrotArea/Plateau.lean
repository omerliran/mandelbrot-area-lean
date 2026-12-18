module

public import MandelbrotArea.Elementary
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decoding an integer on a closed interval

A triangular wave changes sign at each integer. Away from a small
neighborhood of those integers, multiplying a shifted wave by that
sign gives the fractional part minus one half. A clipped sign makes
the resulting formula continuous on all of ℝ.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.ArithmeticTerm
noncomputable section

/-- Period two, slope one on the interval centered at zero. -/
@[expose] public def triangle (x : ℝ) := Real.arcsin (Real.sin (x*π)) / π

/-- For positive scale K this reads n on [n+1/K, n+1−1/K]. -/
@[expose] public def plateau (K x : ℝ) :=
  x - 1/2 - triangle (x-1/2) * max (0-1) (min 1 (K*triangle x))

public theorem Elementary.tri {f} (p : Elementary f) :
    Elementary (fun x ↦ triangle (f x)) :=
  (p.mul pi).wave.div pi (fun _ ↦ Real.pi_pos)

public theorem Elementary.level {f g} (k : Elementary f) (p : Elementary g) :
    Elementary (fun x ↦ plateau (f x) (g x)) :=
  (p.sub half).sub ((p.sub half).tri.mul ((zero.sub one).sup (one.inf (k.mul p.tri))))

private lemma line {x : ℝ} (p : -(1/2) ≤ x) (q : x ≤ 1/2) : triangle x = x := by
  have t := Real.pi_pos
  rw [triangle,Real.arcsin_sin (by nlinarith) (by nlinarith),mul_div_cancel_right₀ _ t.ne']

public lemma tent {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1) : triangle x = min x (1-x) := by
  rcases le_total x (1/2) with e|e
  · rw [min_eq_left (by linarith),line (by linarith) e]
  rw [min_eq_right (by linarith),← line (x := 1-x) (by linarith) (by linarith)]
  unfold triangle
  rw [sub_mul,one_mul,Real.sin_pi_sub]

public lemma shift (n : ℕ) (x : ℝ) :
    triangle (x+n) = (-1)^n * triangle x := by
  unfold triangle
  rw [add_mul,Real.sin_add_nat_mul_pi]
  rcases neg_one_pow_eq_or ℝ n with h|h
  · rw [h,one_mul,one_mul]
  · rw [h,neg_one_mul,Real.arcsin_neg,neg_one_mul,neg_div]

variable {n : ℕ} {u K : ℝ}

public lemma shifted (n : ℕ) (p : 0 ≤ u) (q : u ≤ 1) :
    triangle (n+u-1/2) = (-1)^n * (u-1/2) := by
  rw [show (n:ℝ)+u-1/2 = u-1/2+n by ring,shift,line (by linarith) (by linarith)]

public lemma plateau_eq (k : 0 < K) (p : 1 ≤ K*u) (q : 1 ≤ K*(1-u)) (n : ℕ) :
    plateau K (n+u) = n := by
  have a : 0 ≤ u := by nlinarith
  have b : u ≤ 1 := by nlinarith
  have v : 1 ≤ K*min u (1-u) := by rw [mul_min_of_nonneg _ _ k.le]; exact le_min p q
  rw [plateau,shifted n a b,add_comm (n:ℝ) u,shift,tent a b]
  rcases neg_one_pow_eq_or ℝ n with h|h
  · rw [h,one_mul,one_mul,min_eq_left v,max_eq_right (by norm_num)]
    ring
  · rw [h,neg_one_mul,neg_one_mul,min_eq_right (by linarith),max_eq_left (by linarith)]
    ring

end
end MandelbrotArea.ArithmeticTerm
