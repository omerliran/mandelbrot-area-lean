module

public import MandelbrotArea.SingleLimits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Recovering a desired real coordinate from a polynomial phase
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

variable {H F G T : ℕ → ℝ} {N K : ℕ → ℕ}

public structure Tuned (N : ℕ → ℕ) (T : ℕ → ℝ) (e : ℕ) (x : ℝ) : Prop where
  pos : ∀ n, 0 < (N n:ℝ)
  above : ∀ n, (N n:ℝ) ≤ T n
  large : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop
  delta : Tendsto (fun n ↦ T n - (N n:ℝ)) atTop (𝓝 0)
  small : Tendsto (fun n ↦ (T n+1)^e * (T n-(N n:ℝ))^2) atTop (𝓝 0)
  target : ∃ K : ℕ → ℕ,
    Tendsto (fun n ↦ (N n:ℝ) * (phase e (T n) - (K n:ℝ))) atTop (𝓝 x)

namespace Tuned
variable (h : Tuned N T e x)
include h

public lemma bound (n : ℕ) : 0 < T n := (h.pos n).trans_le (h.above n)

public lemma unbounded : Tendsto T atTop atTop := tendsto_atTop_mono h.above h.large

public lemma residual
    (k : Tendsto (fun n ↦ (N n:ℝ) * (phase e (T n) - (K n:ℝ))) atTop (𝓝 x)) :
    Tendsto (fun n ↦ phase e (T n) - (K n:ℝ)) atTop (𝓝 0) := by
  have v := h.large.inv_tendsto_atTop.mul k
  rw [zero_mul] at v
  exact v.congr fun n ↦ inv_mul_cancel_left₀ (h.pos n).ne' _

public lemma residual_scaled
    (k : Tendsto (fun n ↦ (N n:ℝ) * (phase e (T n) - (K n:ℝ))) atTop (𝓝 x)) :
    Tendsto (fun n ↦ T n * (phase e (T n) - (K n:ℝ))) atTop (𝓝 x) := by
  have v := k.add (h.delta.mul (h.residual k))
  rw [zero_mul,add_zero] at v
  exact v.congr (fun _ ↦ by ring)

public theorem signal_limit :
    Tendsto (fun n ↦ signal e (T n)) atTop (𝓝 x) := by
  obtain ⟨K,k⟩ := h.target
  have u := h.residual_scaled k
  have v := ((u.abs.mul ((h.residual k).abs.pow 2)).const_mul 16)
  rw [abs_zero,zero_pow (by omega : 2 ≠ 0),mul_zero,mul_zero] at v
  have g : Tendsto (fun n ↦ signal e (T n)-T n*(phase e (T n)-(K n:ℝ))) atTop (𝓝 0) := by
    apply tiny v
    intro n
    rw [signal,← mul_sub,abs_mul,abs_mul]
    linarith only [mul_le_mul_of_nonneg_left (wave_error (phase e (T n)) (K n)) (abs_nonneg (T n))]
  have j := g.add u
  rw [zero_add] at j
  exact j.congr (fun _ ↦ sub_add_cancel _ _)

public lemma penalty_limit :
    Tendsto (fun n ↦ (8*T n+1)*ripple (phase e (T n))^2) atTop (𝓝 0) := by
  obtain ⟨K,k⟩ := h.target
  have d := h.residual k
  have v := (((h.residual_scaled k).const_mul 8).add d).mul d
  have z := v.const_mul (π^2)
  rw [mul_zero,mul_zero] at z
  apply vanishes z (fun n ↦ by have := h.bound n;positivity)
  intro n
  have y := h.bound n
  have w := ripple_bound (phase e (T n)) (K n:ℤ)
  push_cast at w
  linarith only [mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 8*T n+1)]

end Tuned

end Single

end
end MandelbrotArea.Sharp
