module

public import MandelbrotArea.QuadTrackTurn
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
# A uniform score from a half disk in a multiplier chart
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {b' : ℕ → ℂ}
namespace Lift
variable {f g k : ℂ → ℂ} {S : Set ℂ}
open Punctures Prefix
variable {η α ρ : ℝ}
public lemma radius {H : ↑components} (r : AnalyticOnNhd ℂ f disk)
    (q : ∀ z ∈ ball (0:ℂ) (1/2), dist (f z) (central H).val * jac H ≤ 2) :
    ‖deriv f 0‖ * jac H ≤ 8 := by
  have y := jac_pos H
  have b := q 0 (mem_ball_self (by norm_num))
  have m : MapsTo f (ball (0:ℂ) (1/2)) (closedBall (f 0) (4/jac H)) := by
    intro z h
    rw [mem_closedBall,le_div_iff₀ y]
    have w := dist_triangle_right (f z) (f 0) (central H).val
    linarith only [mul_le_mul_of_nonneg_right w y.le,q z h,b]
  have l := Complex.norm_deriv_le_div_of_mapsTo_ball (r.differentiableOn.mono half_disk)
    m (by norm_num)
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ y] at l
  linarith only [l]

public theorem score_bound {H : ↑components} (r : AnalyticOnNhd ℂ f disk) (j : InjOn f disk)
    (l : ‖a‖ < 1)
    (q : ∀ z ∈ ball (0:ℂ) (1/2), dist (f z) (central H).val * jac H ≤ 2) :
    score (f a) H ≤ (2+8/(1-‖a‖)^2)^2 := by
  have y := jac_pos H
  have t := Univalent.growth r j l
  rw [← dist_eq_norm,le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr l))] at t
  have k : dist (f a) (f 0) * jac H ≤ 8/(1-‖a‖)^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr l))]
    have m := mul_le_of_le_one_right (norm_nonneg (deriv f 0)) l.le
    linarith only [mul_le_mul_of_nonneg_right (t.trans m) y.le,radius r q]
  apply pow_le_pow_left₀ (mul_nonneg dist_nonneg y.le)
  linarith only [k,q 0 (mem_ball_self (by norm_num)),
    mul_le_mul_of_nonneg_right (dist_triangle (f a) (f 0) (central H).val) y.le]

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
