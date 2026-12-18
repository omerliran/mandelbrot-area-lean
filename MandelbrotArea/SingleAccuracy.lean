module

public import MandelbrotArea.SingleTone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Convergence with a certificate of proximity to an integer
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

variable {H F G T : ℕ → ℝ} {N K : ℕ → ℕ}

namespace Tuned
variable (h : Tuned N T e (m:ℝ))
include h

public lemma follow_limit :
    ∃ Z : ℕ → ℤ, Tendsto (fun n ↦ follow e (T n)-(Z n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨K,k⟩ := h.target
  have b := h.small.const_mul (((e:ℝ)+1)*e)
  rw [mul_zero] at b
  have a : Tendsto (fun n ↦ follow e (T n)-(N n:ℝ)*phase e (T n)+(N n:ℝ)^(e+1))
      atTop (𝓝 0) := by
    apply tiny b
    intro n
    have j := shift e (h.bound n).le (h.pos n).le (by linarith [h.above n])
    linarith only [j]
  refine ⟨fun n ↦ (N n:ℤ)*K n - (N n:ℤ)^(e+1) + m,?_⟩
  have v := (a.add k).sub_const (m:ℝ)
  rw [zero_add,sub_self] at v
  exact v.congr (fun _ ↦ by push_cast;ring)

public theorem value_limit : Tendsto (fun n ↦ value e (T n)) atTop (𝓝 (m:ℝ)) := by
  obtain ⟨Z,z⟩ := h.follow_limit
  simpa [value] using h.signal_limit.sub (wave_zero z)

public lemma base_limit :
    Tendsto (fun n ↦ (1+((e:ℝ)+1)*e*(T n+1)^e)*ripple (T n)^2) atTop (𝓝 0) := by
  have t := ((h.delta.pow 2).add (h.small.const_mul (((e:ℝ)+1)*e))).const_mul (π^2)
  simp only [mul_zero,zero_pow (by omega : 2 ≠ 0),add_zero] at t
  apply vanishes t (fun n ↦ by have := h.bound n;positivity)
  intro n
  have y := h.bound n
  have w := ripple_bound (T n) (N n:ℤ)
  push_cast at w
  linarith only [mul_le_mul_of_nonneg_left w
    (by positivity : 0 ≤ 1+((e:ℝ)+1)*e*(T n+1)^e)]

public theorem toll_limit : Tendsto (fun n ↦ toll e (T n)) atTop (𝓝 0) := by
  obtain ⟨Z,z⟩ := h.follow_limit
  simpa [toll] using (h.penalty_limit.add ((ripple_zero z).const_mul 8)).add h.base_limit

end Tuned

end Single

end
end MandelbrotArea.Sharp
