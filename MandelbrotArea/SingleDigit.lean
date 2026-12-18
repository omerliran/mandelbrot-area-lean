module

public import MandelbrotArea.SingleLinear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Reading separated digits at a large integer base
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

variable {l r : ℕ}

@[expose] public def base (l n : ℕ) := l*(n+1)
@[expose] public def digit (l b r n : ℕ) := ((b:ℝ)/l)/(base l n:ℝ)^(r+1)

public lemma base_one (p : 0 < l) (n : ℕ) : 1 ≤ (base l n:ℝ) := by
  have h : 0 < base l n := by unfold base;positivity
  exact_mod_cast h

public lemma base_pos (p : 0 < l) (n : ℕ) : 0 < (base l n:ℝ) :=
  zero_lt_one.trans_le (base_one p n)

public lemma base_limit (p : 0 < l) : Tendsto (fun n ↦ (base l n:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro n
  exact_mod_cast (show n ≤ base l n from (Nat.le_succ n).trans
    (Nat.le_mul_of_pos_left _ p))

public lemma lower_digit (p : 0 < l) (v : i ≤ r) (b : ℕ) :
    Tendsto (fun n ↦ (base l n:ℝ)^i * digit l b r n) atTop (𝓝 0) := by
  apply lower_power v (base_one p)
  have y := (base_limit p).inv_tendsto_atTop.const_mul ((b:ℝ)/l)
  rw [mul_zero] at y
  exact y.congr fun n ↦ by
    have := base_pos p n
    simp only [Pi.inv_apply,digit,pow_succ]
    field_simp

@[expose] public def carry (l b r e n : ℕ) :=
  if r < e then scale e*b*(n+1)*(base l n)^(e-r-2) else 0

public lemma earlier (p : 0 < l) (v : r+2 ≤ e) (b n : ℕ) :
    (scale e:ℝ)*(base l n:ℝ)^e * digit l b r n = (carry l b r e n:ℝ) := by
  have h := base_pos p n
  rw [carry,ite_eq_left (show r<e by omega),digit]
  push_cast
  rw [show (base l n:ℝ)^e =
      (base l n:ℝ)^(e-r-2)*(base l n:ℝ)^(r+1)*(base l n:ℝ) by
    rw [← pow_add,← pow_succ,show e-r-2+(r+1)+1=e by omega]]
  have o : (base l n:ℝ) = (l:ℝ)*((n:ℝ)+1) := by simp [base]
  field_simp
  rw [o]
  ring

public lemma current (p : 0 < l) (e b n : ℕ) :
    (base l n:ℝ) * ((scale e:ℝ)*(base l n:ℝ)^e * digit l b e n - carry l b e e n) =
      (scale e:ℝ)*b/l := by
  have := base_pos p n
  rw [carry,ite_eq_right (lt_irrefl _),Nat.cast_zero,sub_zero,digit,pow_succ]
  field_simp

end Single

end
end MandelbrotArea.Sharp
