module

public import MandelbrotArea.SurgeryRootFloorFreeSpeed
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
# A point detecting expansion on the interval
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


open Rescaling Rescaling.Span Punctures.Preimages
open Rescaling.Growth
variable {ι : ℝ}


open Ramified.Landing.FullPull.Gap
open Punctures.Contacts
variable {Q : ℝ} {v : ℂ} {U₀ : ℕ → ℂ → ℂ}

variable {H b α β γ : ℝ}

variable {l q p : ℕ}

/-- Some point of the first disk has derivative large enough to
account for the displacement required by the entire interval. -/
public theorem root_peak (s : c ∉ attracting) (l : m ≤ n) (Z : (quad c)^[n] z = 0)
    (y : dist z c ≤ d) :
    ∃ x ∈ closedBall c d, ‖dyn c m‖ ≤ ‖deriv ((quad c)^[m]) x‖*(d*expansion c m (n+1)) := by
  have o := dist_nonneg.trans y
  have h : AnalyticOnNhd ℂ (deriv ((quad c)^[m])) univ := (iterate_entire c m).deriv
  have L₀ : c ∈ closedBall c d := mem_closedBall_self o
  obtain ⟨x,u,F⟩ := (isCompact_closedBall c d).exists_isMaxOn ⟨_,L₀⟩
    ((h.continuousOn.mono (subset_univ _)).norm)
  have b := (convex_closedBall c d).norm_image_sub_le_of_norm_deriv_le
    (fun w _ ↦ (state c w m).2.differentiableAt)
    (fun _ v ↦ F v) L₀ (mem_closedBall.mpr y)
  rw [← dist_eq_norm,← critical_eq m c,← dist_eq_norm] at b
  let R₀ := ‖deriv ((quad c)^[m]) x‖*d/‖dyn c m‖
  have q := norm_pos_iff.mpr (no_short_of_out s m).nonzero
  have B₀ : dist ((quad c)^[m] z) (critical m c) ≤ R₀*‖dyn c m‖ := by
    unfold R₀
    rw [div_mul_cancel₀ _ q.ne']
    exact b.trans (mul_le_mul_of_nonneg_left y (norm_nonneg _))
  have U₀ := cost_to_root s l Z (show 0 ≤ R₀ by unfold R₀;positivity) B₀
  unfold R₀ at U₀
  rw [div_mul_eq_mul_div,le_div_iff₀ q,one_mul,mul_assoc] at U₀
  exact ⟨x,u,U₀⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
