module

public import MandelbrotArea.RescaleCubicFloor
public import MandelbrotArea.RescalePathInjective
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# Isolation on a path with a cubic derivative bound
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Contacts

public lemma cubic_lower (j : 1 ≤ B) (p : 0 < R) (t : 0 < b)
    (h : Control f x R b B) (u : CubicFloor f x R b B) :
    b ≤ B*(1+B)^3*R*‖deriv f x‖ := by
  apply le_of_mul_le_mul_right _ (pow_pos t 3)
  unfold CubicFloor at u
  have v : b+‖f x‖ ≤ (1+B)*b := by linarith only [h.1]
  linarith only [u,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) v 3)
    (show 0 ≤ B*R*‖deriv f x‖ by positivity)]

/-- Finite packing gives the same number of propagation steps for
the linear and cubic hypotheses. -/
public theorem cubic_inj (K : ℝ) (r : 0 < ε) (v : Real.exp 10 ≤ A) :
    ∃ α : ℝ, 0 < α ∧ ∀ {f : ℂ → ℂ} {S : Set ℂ} {a x : ℂ} {b d : ℝ},
      AnalyticOnNhd ℂ f univ → 0 < b → 0 < d → x ≠ a →
      (∀ z ∈ S, dist z a ≤ K*d) → Crossing S (step * (ε*d)) a x →
      Control f a (ε*d) b A →
      (∀ z ∈ S, ∀ y ∈ closedBall z (ε*d), CubicFloor f y (ε*d) b A) →
      InjOn f (ball x (α*d)) := by
  obtain ⟨m,t⟩ := capacity K (mul_pos step_pos r)
  have u := large_one v
  let B := inflate A (2*m+1)
  have j : A ≤ B := inflate_start u _
  have a' := u.trans j
  let D := 3*B^2 * (B*(1+B)^3)
  have o : 0 ≤ D := by unfold D;positivity
  refine ⟨step*ε/(2*(D+1)),by have := step_pos; positivity,?_⟩
  intro f S a x b d l p q e z h y w
  have R := mul_pos r q
  have H : Control f x (ε*d) b B := by
    rw [← mul_assoc] at h
    apply propagate (P:=fun i t ↦ Control f t (ε*d) b (inflate A i)) t q z h y
    · exact fun i _ G ↦ G.raise p (inflate_base u i)
    intro i g s j _ e F
    rw [inflate]
    exact cubic_extend l (mul_pos r q) p (v.trans (inflate_start u _)) F
      (fun _ k ↦ (w g s _ k).raise p (mul_pos r q) (inflate_start u _))
      (by rw [dist_comm,← mul_assoc];exact e)
  have Y (y) (b' : y ∈ closedBall x (ε*d)) := (w x (h.end_mem e) y b').raise p R j
  have X := cubic_lower a' R p H (Y x (mem_closedBall_self R.le))
  have I : 0 < ‖deriv f x‖ := pos_of_mul_pos_right (p.trans_le X) (by positivity)
  rw [div_mul_eq_mul_div,mul_assoc]
  apply small_inj l o (mul_pos step_pos R) I
  intro y b'
  apply le_of_mul_le_mul_left _ R
  unfold D
  linarith only [(cubic_extend l R p (v.trans j) H Y (mem_ball.mp b').le).2,
    mul_le_mul_of_nonneg_left X (show 0 ≤ 3*B^2 by positivity)]

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
