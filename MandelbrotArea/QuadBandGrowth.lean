module

public import MandelbrotArea.QuadBandStack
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
# Quadratic growth of the analytic even part forced by bounded loss
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

public lemma symmetry (p : 0 < R) (d : AnalyticOnNhd ℂ H (ball 0 R)) :
    AnalyticOnNhd ℂ (symmetric H) (ball 0 R) ∧ deriv (symmetric H) 0 = 0 := by
  constructor
  · intro z m
    have a : -z ∈ ball (0:ℂ) R := by simpa using m
    exact ((d z m).add ((d (-z) a).comp analyticAt_id.neg)).div_const
  have a := (d _ (mem_ball_self p)).differentiableAt.hasDerivAt
  have b : HasDerivAt (fun z ↦ H (-z)) (deriv H 0 * -1) 0 :=
    a.comp_of_eq _ (hasDerivAt_id' (0:ℂ)).neg (by simp)
  exact ((a.fun_add b).div_const 2).deriv.trans (by ring)

public lemma quadratic (d : AnalyticOnNhd ℂ F (ball 0 R)) (j : deriv F 0 = 0)
    (k : ∀ z ∈ ball (0:ℂ) R, ‖F z-F 0‖ ≤ A) (m : z ∈ ball (0:ℂ) R) :
    ‖F z-F 0‖ ≤ (A / R^2)*‖z‖^2 := by
  have e : MapsTo F (ball 0 R) (closedBall (F 0) A) :=
    fun w l ↦ mem_closedBall.mpr (by rw [dist_eq_norm]; exact k w l)
  have l : MapsTo (dslope F 0) (ball 0 R) (closedBall (dslope F 0 0) (A/R)) := by
    rw [dslope_same,j]
    exact fun w b ↦ mem_closedBall_zero_iff.mpr
      (Complex.norm_dslope_le_div_of_mapsTo_ball d.differentiableOn e b)
  have y := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun w b ↦ (d w b).dslope.differentiableAt.differentiableWithinAt) l m
  rw [dslope_same,j,dist_zero_right,dist_zero_right,div_div,← sq] at y
  have v := sub_smul_dslope F 0 z
  rw [sub_zero,smul_eq_mul] at v
  rw [← v,norm_mul]
  exact (mul_le_mul_of_nonneg_left y (norm_nonneg _)).trans (le_of_eq (by ring))

public theorem growth (p : 1 ≤ t) (e : 4096*‖a‖ ≤ t)
    (d : AnalyticOnNhd ℂ H (ball 0 R)) (j : H 0 = 1)
    (m : ℕ) (w : 8^m*t ≤ T) (l : T < R)
    (u : IntegrableOn (Cutoff.loss (normal a H)) (zone t T))
    (b : (∫ z in zone t T, Cutoff.loss (normal a H) z) < m*(7*π/1024)) :
    ∃ z ∈ ball (0:ℂ) R, R^2 < (2048*T^3)*‖symmetric H z - 1‖ := by
  have y : 0 < t := one_pos.trans_le p
  have v : 0 < T := lt_of_lt_of_le (by positivity) w
  have g := v.trans l
  obtain ⟨q,r⟩ := symmetry g d
  have a₀ : symmetric H 0 = 1 := by simp [symmetric,j]
  by_contra! f
  have k : ∀ z ∈ ball (0:ℂ) R, ‖symmetric H z-symmetric H 0‖ ≤ R^2/(2048*T^3) := by
    intro z h
    rw [a₀,le_div_iff₀ (by positivity),mul_comm]
    exact f z h
  apply b.not_ge
  apply stack p e m (d.mono (closedBall_subset_ball l)) u w
  intro z h
  have i := quadratic q r k (closedBall_subset_ball l h)
  rw [a₀] at i
  apply i.trans
  calc
    _ ≤ R^2/(2048*T^3)/R^2*T^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp h) _)
        (by positivity)
    _ = _ := by field_simp

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
