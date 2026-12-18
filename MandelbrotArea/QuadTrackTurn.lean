module

public import MandelbrotArea.QuadTrackSmall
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
# Moving the normalized coordinate toward its omitted endpoint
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
public lemma half_disk : ball (0:ℂ) (1/2) ⊆ disk := ball_subset_ball (by norm_num)

public lemma target (t : 0 < ρ) (v : ρ < 1) (b : ‖z‖ < 1/2) :
    ‖1+(ρ:ℂ)*mobius (-(ρ:ℂ)) z‖ ≤ 4*(1-ρ) := by
  have n : ‖(ρ:ℂ)‖ = ρ := by rw [Complex.norm_real,Real.norm_of_nonneg t.le]
  have h : (1:ℝ)/2 ≤ ‖1 - conj (-(ρ:ℂ))*z‖ := by
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [norm_one,norm_mul,Complex.norm_conj,norm_neg,n]
    nlinarith only [mul_le_of_le_one_left (norm_nonneg z) v.le,b]
  have e := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) h
  have j : 1+(ρ:ℂ)*mobius (-(ρ:ℂ)) z =
      ((1-ρ^2:ℝ):ℂ)/(1 - conj (-(ρ:ℂ))*z) := by
    rw [mobius_def,← mul_div_assoc,add_div' _ _ _ (norm_pos_iff.mp e)]
    simp only [map_neg,Complex.conj_ofReal,Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_pow]
    ring
  rw [j,norm_div,Complex.norm_real,Real.norm_of_nonneg (by nlinarith),div_le_iff₀ e]
  nlinarith only [sq_nonneg (1-ρ),mul_le_mul_of_nonneg_left h (sub_nonneg.mpr v.le)]

public lemma normalize (h : Branch c n ρ g) (t : 0 < ρ) :
    AnalyticOnNhd ℂ (fun z ↦ g ((ρ:ℂ)*z)) disk ∧ InjOn (fun z ↦ g ((ρ:ℂ)*z)) disk ∧
    MapsTo (fun z ↦ (ρ:ℂ)*z) disk (ball 0 ρ) := by
  have m : MapsTo (fun z ↦ (ρ:ℂ)*z) disk (ball 0 ρ) := by
    intro z l
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg t.le]
    exact mul_lt_of_lt_one_right t (mem_ball_zero_iff.mp l)
  refine ⟨fun z l ↦ (h.analytic _ (m l)).comp (analyticAt_const.mul analyticAt_id),?_,m⟩
  intro x u y v e
  exact mul_left_cancel₀ (by exact_mod_cast t.ne' : (ρ:ℂ) ≠ 0) (h.injective (m u) (m v) e)

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
