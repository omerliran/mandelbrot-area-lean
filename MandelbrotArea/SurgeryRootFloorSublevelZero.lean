module

public import MandelbrotArea.SurgeryRootFloorRetain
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Locating a zero by controlling the derivative on one sublevel set
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

variable {ε η T S K : ℝ} {f g F : ℂ → ℂ}


/-- Only the points where the residual has not increased need a
lower derivative bound. -/
public theorem sublevel_zero (h : AnalyticOnNhd ℂ F (closedBall c R)) (p : 0 < B)
    (v : B*‖F c‖ < R)
    (l : ∀ a ∈ ball c R, ‖F a‖ ≤ ‖F c‖ → 1 < B*‖deriv F a‖) :
    ∃ a, F a = 0 ∧ dist a c ≤ B*‖F c‖ := by
  have r := (mul_nonneg p.le (norm_nonneg _)).trans_lt v
  obtain ⟨a,_,m⟩ := (isCompact_closedBall c R).exists_isMinOn
    ⟨c,mem_closedBall_self r.le⟩ (f := fun z ↦ dist z c + B*‖F z‖)
    ((continuous_id.dist continuous_const).continuousOn.add (continuousOn_const.mul h.continuousOn.norm))
  have M : dist a c + B*‖F a‖ ≤ B*‖F c‖ := by
    simpa only [dist_self,zero_add] using (show dist a c + B*‖F a‖ ≤
      dist c c + B*‖F c‖ from m (mem_closedBall_self r.le))
  have D := (le_add_of_nonneg_right (mul_nonneg p.le (norm_nonneg (F a)))).trans M
  have V := mem_ball.mpr (D.trans_lt v)
  refine ⟨a,?_,D⟩
  by_contra Q
  have H := l _ V (le_of_mul_le_mul_left ((le_add_of_nonneg_left dist_nonneg).trans M) p)
  have g := pos_of_mul_pos_right (one_pos.trans H) p.le
  have b : ‖(deriv F a)⁻¹‖ < B := by
    rwa [norm_inv,← one_div,div_lt_iff₀ g]
  obtain ⟨z,Z,t,k,_⟩ := toward (h _ (ball_subset_closedBall V))
    (norm_pos_iff.mp g) b (g:=0) (E:=B) (by rwa [sub_zero]) V Q
  rw [dist_zero_right,dist_zero_right] at t
  have U : dist a c + B*‖F a‖ ≤ dist z c + B*‖F z‖ := m (ball_subset_closedBall Z)
  linarith only [U,dist_triangle z a c,k,congrArg (B * ·) t]

end
end MandelbrotArea.Periods.Surgery.RootFloor
