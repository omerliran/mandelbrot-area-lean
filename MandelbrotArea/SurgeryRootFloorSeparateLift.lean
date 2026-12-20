module

public import MandelbrotArea.SurgeryRootFloorAnnularTotal
public import MandelbrotArea.SurgeryRootFloorLocalized
public import MandelbrotArea.RimReturnPlaneSeparatorDropPeak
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
# Separation of lifted preimages on the scale of a first zero
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn
variable {ε T S K : ℝ}

open ReturnJet.Reciprocal.Translation
variable {η θ : ℝ}


open FlightWindow FlightPressure.Chart.Plane.Exchange.Duration.Duo
open FlightPressure.Chart.Plane.Punctured
variable {ν α : ℝ} {h l q : ℕ}

open Ramified.Landing.FullPull.Gap.RootRing
open Rescaling
open scoped Real

/-- Distortion near a zero converts a separation in critical values
into a separation of their inverse images relative to that zero. -/
public lemma separate_lift (s : InfiniteReturns c) (p : 0 < R)
    (U : InjOn ((quad c)^[m]) (ball c (64*R)))
    (y₀ : (quad c)^[m] y = 0) (y₁ : dist y c ≤ R)
    (k₀ : 1 ≤ K) (f : 4*(K+1)*‖critical m c‖ < R*‖dyn c m‖)
    (u : ‖critical m c‖ ≤ K*‖z‖) (v : ‖z‖ ≤ K*‖critical m c‖) :
    ∃ x, (quad c)^[m] x = z ∧ dist x c ≤ R ∧ dist y c ≤ 16*K*dist x y := by
  have q := one_pos.trans_le k₀
  have D := norm_pos_iff.mpr (s.nonzero m)
  have a : z ∈ ball ((quad c)^[m] c) (R*‖deriv ((quad c)^[m]) c‖/4) := by
    rw [mem_ball,(state c c m).2.deriv,← critical_eq]
    change _ < R*‖dyn c m‖/4
    linarith only [f,v,dist_le_norm_add_norm z (critical m c)]
  obtain ⟨x,g,h⟩ := koebe_quarter' ((iterate_entire c m).mono (subset_univ _))
    (U.mono (ball_subset_ball (by linarith only [p] : R ≤ 64*R))) a
  have t := mem_ball.mp g
  have L : dist y c*‖dyn c m‖ ≤ 4*‖critical m c‖ := by
    by_contra! l
    have P : (0:ℂ) ∈ ball ((quad c)^[m] c) (dist y c*‖deriv ((quad c)^[m]) c‖/4) := by
      rw [mem_ball,(state c c m).2.deriv,← critical_eq,dist_zero_left]
      change _ < dist y c*‖dyn c m‖/4
      linarith only [l]
    obtain ⟨b,e,B⟩ := koebe_quarter' ((iterate_entire c m).mono (subset_univ _))
      (U.mono (ball_subset_ball (by linarith only [p,y₁] : dist y c ≤ 64*R))) P
    have W := mem_ball.mp e
    have j := U (mem_ball.mpr (by linarith only [W,p,y₁] : dist b c < 64*R))
      (mem_ball.mpr (by linarith only [p,y₁] : dist y c < 64*R)) (B.trans y₀.symm)
    exact W.ne (by rw [j])
  have Q : ball y (32*R) ⊆ ball c (64*R) := ball_subset_ball' (by linarith only [p,y₁])
  have A := (physical_growth ((iterate_entire c m).mono (subset_univ _)) U
    (z:=y) (by linarith only [p,y₁])).2
  rw [(state c c m).2.deriv] at A
  change _ ≤ 2*‖dyn c m‖ at A
  have M := (physical_growth ((iterate_entire c m).mono (subset_univ _)) (U.mono Q)
    (z:=x) (by linarith only [p,y₁,t,dist_triangle_right x y c])).1
  rw [h,y₀,dist_zero_right] at M
  refine ⟨x,h,t.le,le_of_mul_le_mul_right ?_ D⟩
  linarith only [L,u,mul_le_mul_of_nonneg_left M q.le,
    mul_le_mul_of_nonneg_left A (show 0 ≤ K*dist x y by positivity)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
