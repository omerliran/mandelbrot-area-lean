module

public import MandelbrotArea.SingleNear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Replacing the nonlinear phase by its integer-base linearization
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

variable {H F G T : ℕ → ℝ} {N K : ℕ → ℕ}

@[expose] public def scale (e : ℕ) := (e+2)*(e+1)

public lemma linear (p : 0 ≤ x) (q : x ≤ y) (e : ℕ) :
    |phase (e+1) y - phase (e+1) x - (scale e:ℝ)*x^e*(y-x)| ≤
      (scale e:ℝ)*e*(y+1)^e*(y-x)^2 := by
  have r := p.trans q
  have h := quadratic e p r (show 1 ≤ y+1 by linarith) (by linarith) (by linarith)
  unfold scale phase
  push_cast
  rw [show (↑e+1+1:ℝ) * y^(e+1) - (↑e+1+1) * x^(e+1) -
      (↑e+2)*(↑e+1)*x^e*(y-x) = (↑e+2)*(y^(e+1)-x^(e+1)-(↑e+1)*x^e*(y-x)) by ring,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ (e:ℝ)+2)]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (e:ℝ)+2)]

public theorem Near.tuned (h : Near N T d) (l : e+1 ≤ 2*d)
    (k : Tendsto (fun n ↦ (N n:ℝ) *
      ((scale e:ℝ)*(N n:ℝ)^e * (T n-(N n:ℝ)) - K n)) atTop (𝓝 x)) :
    Tuned N T (e+1) x := by
  refine ⟨h.pos,h.above,h.large,h.delta,h.error l,
    fun n ↦ (e+2)*(N n)^(e+1)+K n,?_⟩
  have y := (h.scaled (i:=1) (j:=e) (by omega)).const_mul ((scale e:ℝ)*e)
  rw [mul_zero] at y
  have w : Tendsto (fun n ↦ (N n:ℝ) * (phase (e+1) (T n) - phase (e+1) (N n) -
      (scale e:ℝ)*(N n:ℝ)^e*(T n-(N n:ℝ)))) atTop (𝓝 0) := by
    apply tiny y
    intro n
    rw [abs_mul,abs_of_pos (h.pos n)]
    linarith only [mul_le_mul_of_nonneg_left (linear (h.pos n).le (h.above n) e) (h.pos n).le]
  have t := w.add k
  rw [zero_add] at t
  exact t.congr fun n ↦ by
    unfold phase
    push_cast
    ring

end Single

end
end MandelbrotArea.Sharp
