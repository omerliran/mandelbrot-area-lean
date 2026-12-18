module

public import MandelbrotArea.LocalZero
import MandelbrotArea.ShapeInside
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A uniform inverse chart for translations with a small analytic error
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

public structure Near (f : ℂ → ℂ) (c : ℂ) : Prop where
  ana : ∀ x, ‖x‖ ≤ 128 → AnalyticAt ℂ f x
  err : ∀ x, ‖x‖ ≤ 128 → ‖f x - x - c‖ ≤ 1/8

namespace Near
variable (h : Near f c)
include h

public lemma inject (p : ‖x‖ ≤ 32) (q : ‖y‖ ≤ 32) (e : f x = f y) : x = y := by
  let g := fun z ↦ f z-z-c
  have b (z) (hz : z ∈ ball y 65) : ‖z‖ ≤ 128 := by
    rw [mem_ball,dist_eq_norm] at hz
    linarith only [hz,q,norm_sub_norm_le z y]
  have l : AnalyticOnNhd ℂ g (ball y 65) := fun z hz ↦
    ((h.ana _ (b z hz)).sub analyticAt_id).sub analyticAt_const
  have m : MapsTo g (ball y 65) (closedBall (g y) 1) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by unfold g; linarith only [h.err _ (b z hz), h.err y (by linarith only [q])])
  have j : x ∈ ball y 65 := by
    rw [mem_ball,dist_eq_norm]
    linarith only [norm_sub_le x y,p,q]
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball l.differentiableOn m j
  rw [dist_eq_norm,show g x - g y = -(x-y) by unfold g; rw [e]; ring,
    norm_neg,← dist_eq_norm] at d
  exact dist_le_zero.mp (by linarith only [d])

public lemma regular (p : ‖x‖ < 32) : deriv f x ≠ 0 := by
  have i : InjOn f (ball 0 32) := fun _ hx _ hy ↦ h.inject
    (mem_ball_zero_iff.mp hx).le (mem_ball_zero_iff.mp hy).le
  exact i.deriv_ne_zero isOpen_ball (mem_ball_zero_iff.mpr p)
    (h.ana _ (by linarith only [p]))

public lemma solve (p : ‖y-c‖ ≤ 20) :
    ∃ x, ‖x‖ < 32 ∧ f x = y ∧ ‖x‖ ≤ ‖y-c‖ + 1/8 := by
  let V := closedBall (0:ℂ) 32
  have b (z) (hz : z ∈ V) : ‖z‖ ≤ 128 :=
    (mem_closedBall_zero_iff.mp hz).trans (by norm_num)
  have l : AnalyticOnNhd ℂ f V := fun z hz ↦ h.ana z (b z hz)
  have m : y-c ∈ ball (0:ℂ) 32 := mem_ball_zero_iff.mpr (by linarith)
  have u : ‖f (y-c)-y‖ < 1 := by
    have j := h.err _ (b _ (ball_subset_closedBall m))
    rw [show f (y-c)-(y-c)-c = f (y-c)-y by ring] at j
    linarith only [j]
  have k (z) (hz : z ∈ V) : ‖z‖ ≤ ‖f z - y‖ + ‖y-c‖ + 1/8 := by
    have j := norm_sub_le (f z - y + (y-c)) (f z-z-c)
    rw [show f z - y + (y-c) - (f z-z-c) = z by ring] at j
    exact j.trans (add_le_add (norm_add_le _ _) (h.err z (b z hz)))
  have r (z) (hz : z ∈ sphere (0:ℂ) 32) : 1 ≤ ‖f z-y‖ := by
    have j := k z (sphere_subset_closedBall hz)
    rw [mem_sphere,dist_zero_right] at hz
    linarith only [j,hz,p]
  obtain ⟨x,hx,hf⟩ := Renorm.Visits.Punctures.Shape.cover
    (by norm_num : (0:ℝ) < 32) l zero_lt_one m u r
  have d := k x hx
  rw [hf,sub_self,norm_zero,zero_add] at d
  exact ⟨x,by linarith only [d,p],hf,d⟩

end Near

end
end MandelbrotArea.Periods.Perturbation
