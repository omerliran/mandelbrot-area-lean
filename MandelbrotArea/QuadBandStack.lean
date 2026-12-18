module

public import MandelbrotArea.QuadBandArea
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
# Summing the loss on disjoint pairs of annuli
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

public lemma add_cost (p : R ≤ t) (j : r ≤ d) (s : R ≤ T) (q : d ≤ t)
    (u : IntegrableOn (Cutoff.loss F) (zone r T)) :
    (∫ z in zone d R, Cutoff.loss F z) + (∫ z in zone t T, Cutoff.loss F z) ≤
      ∫ z in zone r T, Cutoff.loss F z := by
  have v : zone d R ⊆ zone r T := zone_mono j s
  have w : zone t T ⊆ zone r T := zone_mono (j.trans q) le_rfl
  rw [← setIntegral_union (zone_disjoint p) (zone_measurable _ _) (u.mono_set v) (u.mono_set w)]
  exact setIntegral_mono_set u (Eventually.of_forall (loss_nonneg _))
    (Eventually.of_forall fun _ h ↦ union_subset v w h)

public lemma pair_cost (p : 1 ≤ t) (e : 4096*‖a‖ ≤ t)
    (d : AnalyticOnNhd ℂ H (closedBall 0 (8*t)))
    (u : IntegrableOn (Cutoff.loss (normal a H)) (zone t (8*t)))
    (q : ∀ w ∈ closedBall (0:ℂ) (8*t), ‖symmetric H w - 1‖ ≤ 1/(2048*t)) :
    7*π/1024 ≤ ∫ z in zone t (8*t), Cutoff.loss (normal a H) z := by
  have y := one_pos.trans_le p
  have b := add_cost (by linarith : 4*t ≤ 3*(2*t)) (by linarith : t ≤ 3*t)
    (by linarith : 4*t ≤ 8*t) (by linarith) u
  rw [cost_band y,show (8:ℝ)*t = 4*(2*t) by ring,cost_band (by positivity : 0 < 2*t),
    Complex.ofReal_mul,Complex.ofReal_ofNat,show (4:ℝ)*(2*t)=8*t by ring] at b
  have m : 0 ≤ ∫ z in band, Cutoff.loss (dilate (normal a H) (2*t)) z :=
    integral_nonneg (loss_nonneg _)
  linarith only [lower p e d q,b,mul_nonneg (sq_nonneg t) m]

public theorem stack (p : 1 ≤ t) (e : 4096*‖a‖ ≤ t) (m : ℕ)
    (d : AnalyticOnNhd ℂ H (closedBall 0 R))
    (u : IntegrableOn (Cutoff.loss (normal a H)) (zone t R))
    (l : 8^m*t ≤ R)
    (q : ∀ w ∈ closedBall (0:ℂ) R, ‖symmetric H w - 1‖ ≤ 1/(2048*R)) :
    m*(7*π/1024) ≤ ∫ z in zone t R, Cutoff.loss (normal a H) z := by
  induction m generalizing t with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact integral_nonneg (loss_nonneg _)
  | succ m ih =>
    have k := one_pos.trans_le p
    rw [pow_succ,mul_assoc] at l
    have a₀ : 8*t ≤ R := (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8))).trans l
    have a₁ := ih (by linarith : 1 ≤ 8*t) (by linarith)
      (u.mono_set (zone_mono (by linarith) le_rfl)) l
    have a₂ := pair_cost p e (d.mono (closedBall_subset_closedBall a₀))
      (u.mono_set (zone_mono le_rfl a₀)) (fun w b ↦
        (q w (closedBall_subset_closedBall a₀ b)).trans
        (one_div_le_one_div_of_le (by positivity) (by linarith)))
    have b := add_cost (le_refl (8*t)) le_rfl a₀ (by linarith) u
    push_cast
    linarith only [a₁,a₂,b]

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
