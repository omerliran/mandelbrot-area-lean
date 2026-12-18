module

public import MandelbrotArea.QuadProbeView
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
# Annular loss with exact cancellation of the parameter term
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
public theorem signal (p : View u J F H a v R) (b : Budget c J F X)
    (h : ‖c‖ ≤ 2) (q : u ≠ 0) (l : J = 0) (k : y = H 0) (o : y ≠ 0)
    (e : w ≠ 0) (d : v*w = y) (i : ‖w‖ ≤ t) (r : T < ‖w‖*R)
    (s : R*‖u‖ ≤ 4) (g : 1 ≤ t) (j : 4096*‖a*w^2/y‖ ≤ t)
    (m : ℕ) (f : 8^m*t ≤ T) (w₀ : ‖w^2/y‖*(2*X) < m*(7*π/1024)) :
    ∃ z ∈ ball (0:ℂ) R, ‖y‖*‖w‖^2*R^2 < 2048*T^3*‖symmetric H z - y‖ := by
  have h₀ : AnalyticOnNhd ℂ (renorm y w H) (ball 0 (‖w‖*R)) := fun z t ↦
    ((p.analytic _ (preimage e t)).comp (f:=fun x ↦ x/w) analyticAt_id.div_const).div_const
  have h₁ : renorm y w H 0 = 1 := by rw [renorm,zero_div,← k,div_self o]
  have h₂ := regular_zone (one_pos.trans_le g) (h₀.mono (closedBall_subset_ball r)) (a*w^2/y)
  have h₃ := p.rescaled l o e d i r
  have h₄ : EqOn (Cutoff.loss (normal (a*w^2/y) (renorm y w H)))
      (Cutoff.loss (fun z ↦ u^2/y * F (u/w*z))) (zone t T) := by
    intro z hz
    unfold Cutoff.loss
    rw [h₃ hz,h₃ (show -z ∈ zone t T by simpa [zone] using hz)]
  have h₅ : zone (‖u/w‖*t) (‖u/w‖*T) ⊆ ball (0:ℂ) 4 := fun z hz ↦
    mem_ball_zero_iff.mpr (inclusion (norm_pos_iff.mpr q) (norm_pos_iff.mpr e) i r s hz).2.2
  have h₆ := (setIntegral_mono_set (loss_integrable b.integrable)
    (Eventually.of_forall (loss_nonneg _)) (Eventually.of_forall fun _ m ↦ h₅ m)).trans
    (b.loss_le h l)
  have x : (∫ z in zone t T, Cutoff.loss (normal (a*w^2/y) (renorm y w H)) z) <
      m*(7*π/1024) := by
    rw [setIntegral_congr_fun (zone_measurable t T) h₄,Effective.rescale q o e]
    exact (mul_le_mul_of_nonneg_left h₆ (norm_nonneg _)).trans_lt w₀
  obtain ⟨z,mz,z₀⟩ := growth g j h₀ h₁ m f r h₂ x
  refine ⟨z/w,preimage e mz,?_⟩
  have r₀ : symmetric (renorm y w H) z - 1 =
      (symmetric H (z/w) - y)/y := by
    simp only [symmetric,renorm,neg_div]
    field_simp
  rw [r₀,norm_div,← mul_div_assoc,lt_div_iff₀ (norm_pos_iff.mpr o)] at z₀
  linarith only [z₀]

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
