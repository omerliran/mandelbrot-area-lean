module

public import MandelbrotArea.SurgeryShieldPeriod
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A quadratic remainder on a large logarithmic disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Double

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture

open Shield

public lemma derivative_bound (a : AnalyticOnNhd ℂ f (ball 0 R)) (p : 0 < R) (t : 0 < A)
    (b : ∀ z ∈ ball (0:ℂ) R, ‖f z - f 0‖ ≤ A)
    (l : z ∈ ball (0:ℂ) (R/2)) : ‖deriv f z‖ ≤ 4*A/R := by
  have j : ball z (R/2) ⊆ ball (0:ℂ) R :=
    ball_subset_ball' (by linarith only [mem_ball.mp l])
  have e : MapsTo f (ball z (R/2)) (closedBall (f z) (2*A)) := by
    intro w h
    rw [mem_closedBall]
    apply (dist_triangle_right _ _ (f 0)).trans
    rw [dist_eq_norm,dist_eq_norm]
    linarith only [b w (j h),b z (j (mem_ball_self (half_pos p)))]
  apply (Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun w h ↦ (a _ (j h)).differentiableAt.differentiableWithinAt)
    e (half_pos p)).trans
  field_simp
  linarith

public lemma variation (a : AnalyticOnNhd ℂ f (ball 0 R)) (p : 16 < R) (t : 0 < A)
    (b : ∀ z ∈ ball (0:ℂ) R, ‖f z - f 0‖ ≤ A)
    (l : z ∈ ball (0:ℂ) 8) : ‖deriv f z-deriv f 0‖ ≤ 128*A/R^2 := by
  have y : 0 < R := by linarith only [p]
  have r : 8 < R/2 := by linarith only [p]
  have j : ball (0:ℂ) (R/2) ⊆ ball (0:ℂ) R := ball_subset_ball (by linarith only [p])
  have e : MapsTo (deriv f) (ball 0 (R/2)) (closedBall (deriv f 0) (8*A/R)) := by
    intro w h
    rw [mem_closedBall,dist_eq_norm]
    apply (norm_sub_le _ _).trans
    have h₁ := derivative_bound a y t b h
    have h₂ := derivative_bound a y t b (mem_ball_self (half_pos y))
    rw [le_div_iff₀ y] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun w h ↦ (a _ (j h)).deriv.differentiableAt.differentiableWithinAt) e
    (ball_subset_ball r.le l)
  rw [dist_zero_right,dist_eq_norm] at h
  apply h.trans
  field_simp
  linarith only [mem_ball_zero_iff.mp l]

public theorem remainder (a : AnalyticOnNhd ℂ f (ball 0 R)) (p : 16 < R) (t : 0 < A)
    (b : ∀ z ∈ ball (0:ℂ) R, ‖f z - f 0‖ ≤ A) (l : ‖z‖ < 8) :
    ‖f z-f 0-deriv f 0*z‖ ≤ 128*A/R^2*‖z‖ := by
  let g := fun x ↦ f x - deriv f 0*x
  have j : ball (0:ℂ) 8 ⊆ ball (0:ℂ) R := ball_subset_ball (by linarith only [p])
  have r (x) (h : x ∈ ball (0:ℂ) 8) :
      HasDerivAt g (deriv f x-deriv f 0) x :=
    (a x (j h)).differentiableAt.hasDerivAt.sub (hasDerivAt_const_mul _)
  have k := (convex_ball (0:ℂ) 8).norm_image_sub_le_of_norm_deriv_le
    (fun x h ↦ (r x h).differentiableAt)
    (fun x h ↦ by rw [(r x h).deriv]; exact variation a p t b h)
    (mem_ball_self (by norm_num)) (mem_ball_zero_iff.mpr l)
  unfold g at k
  rwa [mul_zero,sub_zero,sub_zero,sub_right_comm] at k

end Double

end
end MandelbrotArea.Periods.Surgery
