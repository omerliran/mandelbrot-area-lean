module

public import MandelbrotArea.QuadPrefixDominance
public import MandelbrotArea.PushCritical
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
# Cancellation of the common quadratic tail of two simple-pole defects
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
namespace Ratio
open Punctures Prefix
@[expose] public def drop (a z : ℂ) := a⁻¹ * (z⁻¹-(z-a)⁻¹)

public lemma integrable (a : ℂ) (t : ℝ) : IntegrableOn (drop a) (ball 0 t) := by
  have s : IntegrableOn (fun z : ℂ ↦ z⁻¹) (ball 0 t) := by simpa using Pushforward.inv_integrable 0 0 t
  exact (s.sub (Pushforward.inv_integrable _ _ _)).const_mul _

public lemma near (v : a ≠ 0) (t : 2*‖a‖ ≤ R) :
    (∫ z in ball 0 R, ‖drop a z‖) ≤ 8*π+4*π*Real.log (R/(2*‖a‖)) := by
  have y := norm_pos_iff.mpr v
  have b := Pushforward.annulus y t
  rw [setIntegral_sdiff measurableSet_ball (Pushforward.diff_integrable a R)
    (ball_subset_ball t)] at b
  simp only [drop,norm_mul,norm_inv (a:=a),integral_const_mul]
  rw [inv_mul_le_iff₀ y]
  linarith only [b,Pushforward.near_diff a (by positivity : 0 < 2*‖a‖)]

public lemma quadratic (p : a ≠ 0) (h : 2*‖a‖ ≤ ‖z‖) :
    ‖drop a z+1/z^2‖ ≤ 2*‖a‖*(‖z‖^3)⁻¹ := by
  have v := norm_pos_iff.mpr p
  have x : 0 < ‖z‖ := by linarith
  have t : ‖z‖ ≤ 2*‖z-a‖ := by linarith only [norm_sub_norm_le z a,h]
  have u : 0 < ‖z-a‖ := by linarith
  have b := norm_pos_iff.mp x
  have y := norm_pos_iff.mp u
  rw [show drop a z+1/z^2 = -a/(z^2*(z-a)) by unfold drop; field_simp; ring,
    norm_div,norm_neg,norm_mul,norm_pow,← div_eq_mul_inv]
  field_simp
  linarith only [t]

public lemma far (p : a ≠ 0) (q : u ≠ 0) (l : ‖u‖ ≤ ‖a‖) (h : 2*‖a‖ ≤ ‖z‖) :
    ‖drop a z-drop u z‖ ≤ 4*‖a‖*(‖z‖^3)⁻¹ := by
  rw [← add_sub_add_right_eq_sub (drop a z) (drop u z) (1/z^2)]
  refine (norm_sub_le _ _).trans ?_
  linarith only [quadratic p h,quadratic q (by linarith only [h,l] : 2*‖u‖ ≤ ‖z‖),
    mul_le_mul_of_nonneg_right l (show 0 ≤ (‖z‖^3)⁻¹ by positivity)]

end Ratio

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
