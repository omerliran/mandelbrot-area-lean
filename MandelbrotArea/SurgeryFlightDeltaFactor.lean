module

public import MandelbrotArea.SurgeryFlightCutComparison
public import MandelbrotArea.QuadRatioView
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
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
# Exact relative displacement in the simple-pole transfer
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightDelta

open Visits Expansion Julia Envelope Recurrence Rescaling.Span.Powers
open QuadTransfer QuadTransfer.Bands.Test
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open QuadTransfer.Bands.Test.Ratio (drop field)
open scoped Classical

variable {u : ℂ} {b b' : ℕ → ℂ} {d θ η ρ μ ν ι γ X T : ℝ}
variable {F G : ℂ → ℂ}

public lemma split (p : a ≠ 0) (q : u ≠ 0) (z : ℂ) :
    drop a z - drop u z =
      (a-u)/a * (drop (a-u) (z-u) - drop u z) := by
  by_cases e : a = u
  · simp [e]
  have y := sub_ne_zero.mpr e
  unfold Ratio.drop
  rw [sub_sub_sub_cancel_right]
  field_simp
  ring

public lemma bound (p : a ≠ 0) (q : u ≠ 0) (z : ℂ) :
    ‖drop a z - drop u z‖ ≤
      ‖a-u‖/‖a‖ * (‖drop (a-u) (z-u)‖ + ‖drop u z‖) := by
  rw [split p q,norm_mul,norm_div]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)

public lemma far (p : a ≠ 0) (q : u ≠ 0) (f : ‖a-u‖ ≤ ‖a‖/2)
    (g : 4*‖a‖ ≤ ‖z‖) :
    ‖drop a z - drop u z‖ ≤ 4*‖a-u‖*(‖z‖^3)⁻¹ := by
  have v := norm_pos_iff.mpr p
  have w : ‖u‖ ≤ 2*‖a‖ := by
    linarith only [f,v,norm_sub_norm_le u a,norm_sub_rev u a]
  have x : 0 < ‖z‖ := by linarith only [g,v]
  have t : ‖z‖ ≤ 2*‖z-a‖ := by linarith only [norm_sub_norm_le z a,g,v]
  have t' : ‖z‖ ≤ 2*‖z-u‖ := by linarith only [norm_sub_norm_le z u,g,w]
  have y : 0 < ‖z-a‖ := by linarith only [x,t]
  have y' : 0 < ‖z-u‖ := by linarith only [x,t']
  have e : drop a z - drop u z = (u-a)/(z*(z-a)*(z-u)) := by
    have h := norm_pos_iff.mp x
    have i := norm_pos_iff.mp y
    have j := norm_pos_iff.mp y'
    unfold Ratio.drop
    field_simp
    ring
  rw [e,norm_div,norm_sub_rev u a,norm_mul,norm_mul,← div_eq_mul_inv]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul t t' x.le (by positivity)) (norm_nonneg (a-u))]

end FlightDelta

end
end MandelbrotArea.Periods.Surgery
