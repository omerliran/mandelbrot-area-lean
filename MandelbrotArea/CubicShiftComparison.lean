module

public import MandelbrotArea.CubicGuardCoverage
public import MandelbrotArea.RimReturnPlaneBridgeCoverage
public import MandelbrotArea.RimReturnPlaneMotionLimitRate
public import MandelbrotArea.RimReturnPlaneDuoShadow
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Comparing the phase derivatives at a common lag
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Shift

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


open QuadTransfer.Bands.Test
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Surgery.FlightPressure.Chart.Plane
open Punctured.Moment Exchange Exchange.Duration Exchange.Duration.Duo Exchange.Duration.Duo.Revisit
open Punctures.Contacts
open Gap
variable {T θ γ : ℝ} {ι : Type} {I J U₀ V₀ K₀ : ι → ℕ}

open Revisit.Separator.WeakReturn
open Rescaling Rescaling.Span Schottky
open Surgery.FlightPressure

/-- Two branches of the same iterate, measured in units of
the first visit. -/
public theorem comparison (s : InfiniteReturns c)
    (p : 0 < r) (u : i ≤ k) (v : z ∈ ball (0:ℂ) 1)
    (w : j-i = n-l)
    (H : ∀ y ∈ ball (1:ℂ) r, ‖relativeMap (atScale c k z) i j y‖ ≤ M)
    (E : relativeVisit c k i l z ∈ ball (1:ℂ) (r/2)) :
    dist (lagSlope c k l n z) (lagSlope c k i j z) ≤
      16*M/r*(dist (relativeVisit c k i l z) 1/r) := by
  let a := atScale c k z
  have A : a ∈ ball c (proximity c k) := by
    rw [mem_ball,show a = _ from rfl,scale_distance s]
    exact mul_lt_of_lt_one_right (proximity_pos s.exceptional_mem.2 _) (mem_ball_zero_iff.mp v)
  have X := gap_clear c k _ A i (Nat.lt_succ_of_le u)
  have d : AnalyticOnNhd ℂ (relativeMap a i j) (ball 1 r) := by
    intro y _
    have T₀ : AnalyticAt ℂ (fun b ↦ critical i a*b) y :=
      analyticAt_const.fun_mul analyticAt_id
    exact ((iterate_entire a (j-i) _ (mem_univ _)).comp T₀).div analyticAt_const X
  have F := scaled_slope p d H E
  change critical i a ≠ 0 at X
  rw [relative_center X,relative_slope X] at F
  have Z : critical i a * relativeVisit c k i l z = critical l a :=
    mul_div_cancel₀ _ X
  have d₀ : deriv ((quad a)^[j-i]) (critical l a) = mulAt a (critical l a) (j-i) :=
    (state a (critical l a) (j-i)).2.deriv
  rw [Z,← d₀] at F
  unfold lagSlope
  rw [← w]
  exact F
end Shift

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
