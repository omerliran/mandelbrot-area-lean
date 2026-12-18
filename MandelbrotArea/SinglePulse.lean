module

public import MandelbrotArea.SingleTaylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Two neighboring powers giving an integer with a controlled error
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

@[expose] public def wave (t : ℝ) := Real.sin (t*(2*π))/(2*π)
@[expose] public def phase (e : ℕ) (t : ℝ) := ((e:ℝ)+1) * t^e
@[expose] public def follow (e : ℕ) (t : ℝ) := (e:ℝ) * t^(e+1)
@[expose] public def signal (e : ℕ) (t : ℝ) := t * wave (phase e t)
@[expose] public def value (e : ℕ) (t : ℝ) := signal e t - wave (follow e t)

@[expose] public def toll (e : ℕ) (t : ℝ) :=
  (8*t+1)*ripple (phase e t)^2 + 8*ripple (follow e t)^2 +
  (1+((e:ℝ)+1)*e*(t+1)^e)*ripple t^2

@[expose] public def rounded (e : ℕ) (t : ℝ) : ℤ :=
  (snap (follow e t):ℤ) - snap t * (snap (phase e t):ℤ) + (snap t:ℤ)^(e+1)

public lemma wave_dist (x : ℝ) (n : ℕ) : |wave x| ≤ |x - n| := by
  have h : 0 < 2*π := by positivity
  rw [wave,← Real.sin_sub_nat_mul_two_pi _ n,← sub_mul,abs_div,abs_of_pos h,div_le_iff₀ h]
  exact Real.abs_sin_le_abs.trans (by rw [abs_mul,abs_of_pos h])

public lemma wave_near (u : 0 ≤ x) : wave x ^ 2 ≤ ripple x ^ 2 :=
  (sq_le_sq.mpr (wave_dist x (snap x))).trans (error u)

public lemma shift (e : ℕ) (p : 0 ≤ t) (q : 0 ≤ x) (b : x ≤ t+1) :
    |follow e t - x*phase e t + x^(e+1)| ≤ ((e:ℝ)+1)*e*(t+1)^e*(t-x)^2 := by
  have a := quadratic e p q (show 1 ≤ t+1 by linarith) (by linarith) b
  rw [sub_sq_comm x t] at a
  rw [show follow e t - x*phase e t + x^(e+1) =
    x^(e+1)-t^(e+1)-((e:ℝ)+1)*t^e*(x-t) by unfold phase follow;rw [pow_succ t];ring]
  exact a

public lemma round_le (u : 0 ≤ t) : (snap t:ℝ) ≤ t+1 := by
  rw [snap_cast u]
  linarith only [(abs_le.mp (abs_sub_round t)).1]

public lemma mismatch (p : 0 ≤ t) (q : 0 ≤ x) :
    |(t-(snap t:ℝ))*(x-(snap x:ℝ))| ≤ ripple t^2 + ripple x^2 := by
  rw [abs_mul]
  nlinarith only [error p,error q,sq_abs (t-(snap t:ℝ)),sq_abs (x-(snap x:ℝ)),
    sq_nonneg (|t-(snap t:ℝ)|-|x-(snap x:ℝ)|),
    sq_nonneg (t-(snap t:ℝ)),sq_nonneg (x-(snap x:ℝ))]

public theorem close (e : ℕ) (p : 0 ≤ t) :
    |value e t - (rounded e t:ℝ)| ≤ toll e t := by
  have u : 0 ≤ phase e t := by unfold phase;positivity
  have v : 0 ≤ follow e t := by unfold follow;positivity
  have g := shift e p (by positivity : 0 ≤ (snap t:ℝ)) (round_le p)
  have l := mul_le_mul_of_nonneg_left (approximate u) p
  have w := mul_le_mul_of_nonneg_left (error p) (by positivity : 0 ≤ ((e:ℝ)+1)*e*(t+1)^e)
  have a := abs_le.mp (approximate v)
  have o := abs_le.mp (mismatch p u)
  have f := abs_le.mp (show |t*(flat (phase e t)-(snap (phase e t):ℝ))| ≤
      t*(8*ripple (phase e t)^2) by rw [abs_mul,abs_of_nonneg p];exact l)
  unfold value signal rounded toll wave
  push_cast
  simp only [flat] at a f
  apply abs_le.mpr
  constructor <;> linarith only [a.1,a.2,o.1,o.2,f.1,f.2,(abs_le.mp g).1,(abs_le.mp g).2,w]

end Single

end
end MandelbrotArea.Sharp
