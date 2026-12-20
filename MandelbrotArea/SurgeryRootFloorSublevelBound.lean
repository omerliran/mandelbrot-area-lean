module

public import MandelbrotArea.SurgeryRootFloorSpatialCoverage
public import MandelbrotArea.SurgeryShieldSlope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Affine.Convex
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
# Control of a holomorphic image from a derivative bound up to first exit
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {ε η T S K : ℝ} {f g F : ℂ → ℂ}


open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit
variable {G ρ : ℝ}


variable {W U V : ℝ}


/-- Derivative control until the first exit suffices to keep
the whole image inside the chosen disk. -/
public theorem sublevel_bound (h : AnalyticOnNhd ℂ F (ball c R)) (b : 0 < B)
    (p : 0 < R) (q : ‖F c‖+B*R ≤ U)
    (e : ∀ z ∈ ball c R, ‖F z‖ ≤ U → ‖deriv F z‖ ≤ B) :
    ∀ z ∈ ball c R, ‖F z‖ < U := by
  intro z v
  by_contra! Q
  let X := closedBall c (dist z c)
  have I : X ⊆ ball c R := closedBall_subset_ball (mem_ball.mp v)
  have L : ContinuousOn (fun t ↦ ‖F t‖) X := (h.continuousOn.mono I).norm
  have Y : IsCompact (X ∩ (fun t ↦ ‖F t‖) ⁻¹' {U}) :=
    (isCompact_closedBall _ _).of_isClosed_subset
      (L.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
      inter_subset_left
  have r : ‖F c‖ < U := by linarith only [q,mul_pos b p]
  obtain ⟨w,m,t⟩ := (convex_closedBall c (dist z c)).isPreconnected.intermediate_value
    (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl) L
    (show U ∈ Icc ‖F c‖ ‖F z‖ from ⟨r.le,Q⟩)
  obtain ⟨y,⟨u,k⟩,g⟩ := Y.exists_isMinOn ⟨w,m,t⟩
    (continuous_const.dist continuous_id : Continuous (dist c)).continuousOn
  change ‖F y‖ = U at k
  have M := (convex_closedBall c (dist z c)).segment_subset (mem_closedBall_self dist_nonneg) u
  have V (x) (j : x ∈ segment ℝ c y) : ‖F x‖ ≤ U := by
    by_contra! d
    have s : x ≠ y := fun a ↦ d.ne ((congrArg (fun t ↦ ‖F t‖) a).trans k).symm
    have A := (convex_closedBall c (dist z c)).segment_subset
      (mem_closedBall_self dist_nonneg) (M j)
    obtain ⟨a,l,N⟩ := (convex_segment c x).isPreconnected.intermediate_value
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) (L.mono A)
      (show U ∈ Icc ‖F c‖ ‖F x‖ from ⟨r.le,d.le⟩)
    have D : dist c y ≤ dist c a := g ⟨A l,N⟩
    linarith only [D,dist_add_dist_of_mem_segment l,dist_add_dist_of_mem_segment j,
      dist_pos.mpr s,dist_nonneg (x:=a) (y:=x)]
  have d := (convex_segment c y).norm_image_sub_le_of_norm_deriv_le
    (fun _ j ↦ (h _ (I (M j))).differentiableAt)
    (fun _ j ↦ e _ (I (M j)) (V _ j)) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [← dist_eq_norm y c] at d
  linarith only [d,k,q,norm_sub_norm_le (F y) (F c),mul_lt_mul_of_pos_left (mem_ball.mp (I u)) b]

end
end MandelbrotArea.Periods.Surgery.RootFloor
