module

public import MandelbrotArea.RescaleUniformFloor
public import MandelbrotArea.BlochDisk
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
# Relative slope and local injectivity on a controlled disk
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

open Contraction.Carve
variable {η ι σ α β γ D H M : ℝ}

/-- Lower derivative information at the base point of a controlled
disk turns the value bound into a relative slope bound. -/
public lemma lower (j : 1 ≤ B) (p : 0 < R) (t : 0 < b)
    (h : Control f x R b B) (u : Floor f x R b B) :
    b ≤ B*(1+B)*R*‖deriv f x‖ := by
  apply le_of_mul_le_mul_right _ t
  unfold Floor at u
  linarith only [u,mul_le_mul_of_nonneg_left h.1
    (show 0 ≤ B*R*‖deriv f x‖ by positivity)]

@[expose] public def distortion (B : ℝ) := 3*B^2*(B*(1+B))

public lemma slope_upper (l : AnalyticOnNhd ℂ f univ) (j : Real.exp 10 ≤ B)
    (p : 0 < R) (t : 0 < b) (h : Control f x R b B)
    (u : ∀ z ∈ closedBall x R, Floor f z R b B) (m : dist y x ≤ step*R) :
    ‖deriv f y‖ ≤ distortion B * ‖deriv f x‖ := by
  have s := lower (large_one j) p t h (u x (mem_closedBall_self p.le))
  apply le_of_mul_le_mul_left _ p
  unfold distortion
  linarith only [(extend l p t j h u m).2,
    mul_le_mul_of_nonneg_left s (show 0 ≤ 3*B^2 by positivity)]

public lemma small_inj (l : AnalyticOnNhd ℂ f univ) (q : 0 ≤ T)
    (p : 0 < R) (h : 0 < ‖deriv f x‖)
    (u : ∀ z ∈ ball x R, ‖deriv f z‖ ≤ T*‖deriv f x‖) :
    InjOn f (ball x (R/(2*(T+1)))) := by
  have k : ball x (R/(2*(T+1))) ⊆ ball x R :=
    ball_subset_ball (div_le_self p.le (by linarith only [q]))
  apply Schottky.injective (l.mono (subset_univ _)) h
  intro z e
  have a : MapsTo (deriv f) (ball x R) (closedBall (deriv f x) ((T+1)*‖deriv f x‖)) := by
    intro y t
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [u y t])
  rw [← dist_eq_norm]
  apply (Complex.dist_le_div_mul_dist_of_mapsTo_ball (l.deriv.mono
    (subset_univ _)).differentiableOn a (k e)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ p]
  have w := (lt_div_iff₀ (by positivity)).mp (mem_ball.mp e)
  linarith only [mul_lt_mul_of_pos_left w h]

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
