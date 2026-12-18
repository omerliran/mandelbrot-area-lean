module

public import MandelbrotArea.SingleAccuracy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Small displacements on several power scales
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

variable {H F G T : ℕ → ℝ} {N K : ℕ → ℕ}

public lemma lower_power (l : i ≤ j) (a : ∀ n, 1 ≤ H n)
    (h : Tendsto (fun n ↦ H n ^ j * F n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ H n ^ i * F n) atTop (𝓝 0) := by
  have k := h.abs
  rw [abs_zero] at k
  apply tiny k
  intro n
  have b := zero_le_one.trans (a n)
  rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg b _),abs_of_nonneg (pow_nonneg b _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (a n) l) (abs_nonneg _)

public structure Near (N : ℕ → ℕ) (T : ℕ → ℝ) (d : ℕ) : Prop where
  base : ∀ n, 1 ≤ (N n:ℝ)
  above : ∀ n, (N n:ℝ) ≤ T n
  large : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop
  close : Tendsto (fun n ↦ (N n:ℝ)^d * (T n - (N n:ℝ))) atTop (𝓝 0)

namespace Near
variable (h : Near N T d)
include h

public lemma pos (n : ℕ) : 0 < (N n:ℝ) := zero_lt_one.trans_le (h.base n)

public lemma delta : Tendsto (fun n ↦ T n - (N n:ℝ)) atTop (𝓝 0) := by
  simpa using lower_power (Nat.zero_le d) h.base h.close

public lemma ratio : Tendsto (fun n ↦ (T n + 1)/(N n:ℝ)) atTop (𝓝 1) := by
  have t := (((h.delta.add_const 1).mul h.large.inv_tendsto_atTop).add_const 1)
  rw [mul_zero,zero_add] at t
  exact t.congr fun n ↦ by
    have := h.pos n
    simp only [Pi.inv_apply]
    field_simp
    ring

public lemma scaled (l : i+j ≤ 2*d) :
    Tendsto (fun n ↦ (N n:ℝ)^i * (T n+1)^j * (T n-(N n:ℝ))^2) atTop (𝓝 0) := by
  have y : Tendsto (fun n ↦ (N n:ℝ)^(2*d) * (T n-(N n:ℝ))^2) atTop (𝓝 0) := by
    have a := h.close.pow 2
    simp only [zero_pow (by omega : 2 ≠ 0),mul_pow,← pow_mul] at a
    rw [Nat.mul_comm]
    exact a
  have b := (lower_power l h.base y).mul (h.ratio.pow j)
  rw [zero_mul] at b
  exact b.congr fun n ↦ by
    have := h.pos n
    rw [pow_add,div_pow]
    field_simp

public lemma error (l : e ≤ 2*d) :
    Tendsto (fun n ↦ (T n+1)^e * (T n-(N n:ℝ))^2) atTop (𝓝 0) := by
  simpa using h.scaled (i:=0) (j:=e) (by omega)

end Near

end Single

end
end MandelbrotArea.Sharp
