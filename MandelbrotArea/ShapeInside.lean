module

public import MandelbrotArea.ShapeCardioid
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Ray.Misc.Complex
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
An inner inclusion for a uniform perturbation of the cardioid
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

public theorem cover (p : 0 < r) (v : AnalyticOnNhd ℂ F (closedBall a r))
    (o : 0 < d) (k : w ∈ ball a r) (m : ‖F w - b‖ < d)
    (l : ∀ z ∈ sphere a r, d ≤ ‖F z - b‖) :
    b ∈ F '' closedBall a r := by
  by_contra e
  have y (z) (hz : z ∈ closedBall a r) : F z-b ≠ 0 :=
    sub_ne_zero.mpr (fun j ↦ e ⟨z,hz,j⟩)
  have h : AnalyticOnNhd ℂ (fun z ↦ (F z-b)⁻¹) (closure (ball a r)) := fun z hz ↦
    ((v z (closure_ball_subset_closedBall hz)).sub analyticAt_const).inv
      (y z (closure_ball_subset_closedBall hz))
  have u : ‖(F w-b)⁻¹‖ ≤ d⁻¹ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      h.differentiableOn.diffContOnCl ?_ (subset_closure k)
    intro z hz
    rw [frontier_ball _ p.ne'] at hz
    rw [norm_inv]
    exact (inv_le_inv₀ (o.trans_le (l _ hz)) o).mpr (l _ hz)
  rw [norm_inv,inv_le_inv₀ (norm_pos_iff.mpr (y w (ball_subset_closedBall k))) o] at u
  exact m.not_ge u

public lemma apart (p : 0 < δ) (m : ‖w‖ < 1-δ) (z : ℂ) (t : ‖z‖ = 1-δ/2) :
    δ^2/8 ≤ ‖Interior.parameter z - Interior.parameter w‖ := by
  have a : δ/2 ≤ ‖z-w‖ := by linarith only [norm_sub_norm_le z w,m,t]
  have b : δ ≤ ‖2-(z+w)‖ := by
    have j := norm_sub_norm_le (2:ℂ) (z+w)
    rw [Complex.norm_two] at j
    linarith only [j,m,t,norm_add_le z w,p]
  rw [show Interior.parameter z - Interior.parameter w = (z-w)*(2-(z+w))/4 by
    unfold Interior.parameter; ring,norm_div,norm_mul,Complex.norm_ofNat]
  linarith only [mul_le_mul a b p.le (norm_nonneg _)]

@[expose] public def NearCurve (F : ℂ → ℂ) (δ : ℝ) :=
  ∀ z ∈ ball (0:ℂ) 1, ‖F z - Interior.parameter z‖ ≤ δ^2/64

public lemma inner (p : 0 < δ) (q : δ < 1) (u : AnalyticOnNhd ℂ F (ball 0 1))
    (v : NearCurve F δ) :
    Interior.parameter '' ball 0 (1-δ) ⊆ F '' ball 0 1 := by
  rintro _ ⟨w,t,rfl⟩
  have b := mem_ball_zero_iff.mp t
  have s : closedBall (0:ℂ) (1-δ/2) ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
  have i : w ∈ ball (0:ℂ) (1-δ/2) := mem_ball_zero_iff.mpr (by linarith)
  refine image_mono s (cover (by linarith) (u.mono s) (show 0 < δ^2/16 by positivity)
    i ((v w (s (ball_subset_closedBall i))).trans_lt (by linarith [sq_pos_of_pos p])) ?_)
  intro z hz
  have h := apart p b z (by rwa [mem_sphere,dist_zero_right] at hz)
  have j := norm_sub_le (F z - Interior.parameter w) (F z - Interior.parameter z)
  rw [sub_sub_sub_cancel_left] at j
  linarith only [h,j,v _ (s (sphere_subset_closedBall hz)),sq_nonneg δ]

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
