module

public import MandelbrotArea.Reversion
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
A quantitative disk in the image of any holomorphic function

Maximize the derivative weighted by the distance to the boundary
of a smaller disk. Schwarz's lemma then gives injectivity on a
controlled disk. The last step is the quarter theorem.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Schottky
noncomputable section

variable {f : ℂ → ℂ} {c a : ℂ} {r d : ℝ}

public lemma injective (h : AnalyticOnNhd ℂ f (ball a d))
    (p : 0 < ‖deriv f a‖)
    (t : ∀ z ∈ ball a d, ‖deriv f z - deriv f a‖ ≤ ‖deriv f a‖/2) :
    InjOn f (ball a d) := by
  let F := fun z ↦ f z - deriv f a * z
  have m (z) (hz : z ∈ ball a d) : HasDerivAt F (deriv f z-deriv f a) z := by
    simpa using (h z hz).differentiableAt.hasDerivAt.fun_sub
      ((hasDerivAt_id' z).const_mul (deriv f a))
  intro x hx y hy e
  have l := (convex_ball a d).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ (m z hz).differentiableAt) (fun z hz ↦ (m z hz).deriv ▸ t z hz) hy hx
  have j : F x - F y = deriv f a * (y-x) := by unfold F; rw [e]; ring
  rw [j,norm_mul,norm_sub_rev x] at l
  by_contra n
  have q := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm n))
  linarith [mul_pos p q]

public lemma derivative_disk (h : AnalyticOnNhd ℂ f (ball a (d/2))) (y : 0 < d)
    (p : 0 < ‖deriv f a‖)
    (u : ∀ z ∈ ball a (d/2), ‖deriv f z‖ ≤ 2*‖deriv f a‖) :
    InjOn f (ball a (d/12)) := by
  have v : ball a (d/12) ⊆ ball a (d/2) := ball_subset_ball (by linarith)
  refine injective (h.mono v) p fun z hz ↦ ?_
  have g : MapsTo (deriv f) (ball a (d/2)) (closedBall (deriv f a) (3*‖deriv f a‖)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [u _ hw])
  have e := Complex.dist_le_div_mul_dist_of_mapsTo_ball h.deriv.differentiableOn g (v hz)
  rw [← dist_eq_norm]
  refine e.trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [mul_lt_mul_of_pos_left (mem_ball.mp hz) p]

public theorem bloch (h : AnalyticOnNhd ℂ f (ball c r)) (y : 0 < r) :
    ∃ z, ball z (r*‖deriv f c‖/96) ⊆ f '' ball c r := by
  by_cases v : deriv f c = 0
  · exact ⟨f c,by simp [v]⟩
  let F := fun z ↦ (r/2-dist z c)*‖deriv f z‖
  have b : closedBall c (r/2) ⊆ ball c r := closedBall_subset_ball (half_lt_self y)
  have a : ContinuousOn F (closedBall c (r/2)) :=
    (continuousOn_const.sub ((continuous_id.dist continuous_const).continuousOn)).mul
      (h.deriv.continuousOn.norm.mono b)
  obtain ⟨z,hz,m⟩ := (isCompact_closedBall c (r/2)).exists_isMaxOn
    (nonempty_closedBall.mpr (half_pos y).le) a
  let d := r/2-dist z c
  have u : r/2*‖deriv f c‖ ≤ d*‖deriv f z‖ := by
    simpa only [F,dist_self,sub_zero] using (show F c ≤ F z from m (mem_closedBall_self (half_pos y).le))
  have p : 0 < d*‖deriv f z‖ :=
    (mul_pos (half_pos y) (norm_pos_iff.mpr v)).trans_le u
  have d0 := pos_of_mul_pos_left p (norm_nonneg _)
  have t : ball z (d/2) ⊆ ball c (r/2) :=
    ball_subset_ball' (by unfold d at *; linarith)
  have k : ball z (d/2) ⊆ ball c r := t.trans (ball_subset_ball (half_lt_self y).le)
  have l : InjOn f (ball z (d/12)) := by
    refine derivative_disk (h.mono k) d0 (pos_of_mul_pos_right p d0.le) fun x hx ↦ ?_
    have j : d/2 ≤ r/2-dist x c := by
      have a := dist_triangle x z c
      have s := mem_ball.mp hx
      unfold d at *
      linarith
    have e : (r/2-dist x c)*‖deriv f x‖ ≤ d*‖deriv f z‖ :=
      m (ball_subset_closedBall (t hx))
    apply le_of_mul_le_mul_left _ d0
    linarith [mul_le_mul_of_nonneg_right j (norm_nonneg (deriv f x))]
  have w : ball z (d/12) ⊆ ball c r := (ball_subset_ball (by linarith)).trans k
  exact ⟨f z,(ball_subset_ball (by linarith)).trans
    ((koebe_quarter' (h.mono w) l).trans (image_mono w))⟩

end
end MandelbrotArea.Schottky
