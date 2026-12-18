module

public import MandelbrotArea.RescaleRun
public import MandelbrotArea.RescaleLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# A lower bound on the ratio of the two forced return times
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Two
variable (h : Two c w n B i j l)
include h

public lemma remainder (a : 1 ≤ A) (e : ‖dyn c (l+1)‖ ≤ A)
    (b : 8*dilation A k < 2*B^2) (v : k*(l+1) ≤ gap i j) :
    k*(l+1)+l ≤ gap i j := by
  obtain ⟨x,z,r⟩ := h.near
  obtain ⟨m,d⟩ := Nat.exists_eq_add_of_le v
  rw [d,Nat.add_comm,iterate_add_apply] at z
  by_contra! g
  apply h.first (by omega : m < l) _ z
  apply (h.repeat_le a e b r.le).trans_lt
  apply mul_lt_mul_of_pos_right _ h.radius_pos
  linarith only [b,dilation.large a k]

public lemma excludes (s : NoShort c n) (a : 1 ≤ A) (e : ‖dyn c (l+1)‖ ≤ A)
    (b : 4*(81*A)^(2^k) ≤ B^2) : gap i j ≠ k*(l+1)+l := by
  intro v
  have d := h.ending a e (dilation.below a b)
  rw [← v] at d
  have r := h.step.scale.separation s h.short
  have z := h.squared e
  rw [← dilation.exact] at b
  have g := zero_le_one.trans (dilation.large a k)
  have m := h.radius_pos
  linarith only [mul_lt_mul_of_pos_right r m,
    mul_le_mul_of_nonneg_left d (norm_nonneg (critical l c)),
    mul_le_mul_of_nonneg_left z g,mul_le_mul_of_nonneg_right b m.le,
    mul_nonneg (mul_nonneg (zero_le_one.trans a) g) m.le]

/-- For a slow last return, the ratio of the preceding return length to
the last one exceeds each fixed integer once B is large. -/
public theorem ratio (s : NoShort c n) (a : 1 ≤ A) (e : ‖dyn c (l+1)‖ ≤ A)
    (b : 4*(81*A)^(2^k) ≤ B^2) : (k+1)*(l+1) ≤ gap i j := by
  have f (m : ℕ) (t : m ≤ k) : 4*(81*A)^(2^m) ≤ B^2 := by
    rw [← dilation.exact] at b ⊢
    have p : 0 ≤ 81*A := by linarith only [a]
    linarith only [b,mul_le_mul_of_nonneg_left (dilation.mono a t) p]
  suffices aux : ∀ m ≤ k+1, m*(l+1) ≤ gap i j from aux _ le_rfl
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro u
    have z := f m (by omega)
    have y := h.remainder a e (dilation.below a z) (ih (by omega))
    have k' := h.excludes s a e z
    rw [Nat.succ_mul]
    omega

end Two

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
