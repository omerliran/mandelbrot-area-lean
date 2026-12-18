module

public import MandelbrotArea.SingleSimultaneous
public import MandelbrotArea.SharpSyntax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Error propagation through integer polynomials
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

public inductive Formula (α : Type)
  | var : α → Formula α
  | const : ℕ → Formula α
  | add : Formula α → Formula α → Formula α
  | sub : Formula α → Formula α → Formula α
  | mul : Formula α → Formula α → Formula α

variable {α : Type}
namespace Formula
variable {g h : α → ℝ}


@[expose] public def eval (x : α → ℝ) : Formula α → ℝ
  | .var i => x i
  | .const n => n
  | .add a b => a.eval x + b.eval x
  | .sub a b => a.eval x - b.eval x
  | .mul a b => a.eval x * b.eval x

@[expose] public def radius (x r : α → ℝ) : Formula α → ℝ
  | .var i => r i
  | .const _ => 0
  | .add a b => a.radius x r + b.radius x r
  | .sub a b => a.radius x r + b.radius x r
  | .mul a b => (a.eval x ^ 2 + 1) * b.radius x r +
      (b.eval x ^ 2 + 1) * a.radius x r + a.radius x r * b.radius x r

@[expose] public def lower (x r : α → ℝ) (a : Formula α) := a.eval x - a.radius x r

public lemma product {A B : ℝ} (h : |x-u| ≤ A) (j : |y-v| ≤ B) :
    |x*y-u*v| ≤ (x^2+1)*B+(y^2+1)*A+A*B := by
  have a : |x| ≤ x^2+1 := by nlinarith [sq_abs x]
  have b : |y| ≤ y^2+1 := by nlinarith [sq_abs y]
  rw [show x*y-u*v=x*(y-v)+y*(x-u)-(x-u)*(y-v) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul (x-u)]
  exact add_le_add ((abs_add_le _ _).trans (by
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul a j (abs_nonneg _) (by positivity))
      (mul_le_mul b h (abs_nonneg _) (by positivity))))
    (mul_le_mul h j (abs_nonneg _) ((abs_nonneg _).trans h))

public lemma controls {r : α → ℝ} (v : ∀ i, |g i-h i| ≤ r i) (f : Formula α) :
    |f.eval g - f.eval h| ≤ f.radius g r := by
  induction f with
  | var i => exact v i
  | const n => simp [eval,radius]
  | add a b ha hb =>
    rw [eval,eval,radius,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  | sub a b ha hb =>
    rw [eval,eval,radius,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add ha hb)
  | mul a b ha hb => exact product ha hb

public lemma le {r : α → ℝ} (v : ∀ i, |g i-h i| ≤ r i) (f : Formula α) :
    f.lower g r ≤ f.eval h := by
  unfold lower
  linarith only [(abs_le.mp (controls v f)).2]

public lemma radius_zero (f : Formula α) : f.radius g (fun _ ↦ 0) = 0 := by
  induction f <;> simp_all [radius]

end Formula

end Single

end
end MandelbrotArea.Sharp
