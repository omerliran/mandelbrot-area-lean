module

public import MandelbrotArea.QuadBandWeights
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
# Even part of a pole at distance at least twice the testing radius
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

namespace Weight

public lemma separation (o : x ≠ 0) (l : 2*‖z‖ ≤ ‖x‖) :
    ‖x‖^2 ≤ 2*‖x^2-z^2‖ ∧ 0 < ‖x^2-z^2‖ := by
  have b := norm_sub_norm_le (x^2) (z^2)
  rw [norm_pow,norm_pow] at b
  have h := pow_le_pow_left₀ (by positivity) l 2
  constructor <;> linarith only [b,h,sq_pos_of_pos (norm_pos_iff.mpr o)]

public lemma atom_eq (o : x ≠ 0) (l : 2*‖z‖ ≤ ‖x‖) (y : ℂ) :
    symmetric (pole x y) z - pole x y 0 =
      z^2*(3*x^2-z^2)/(x^2*(x^2-z^2)^2) - y*z^2/(x*(x^2-z^2)) := by
  have w := norm_pos_iff.mp (separation o l).2
  have a : z-x ≠ 0 := sub_ne_zero.mpr (fun e ↦ w (by rw [e,sub_self]))
  have b : -z-x ≠ 0 := sub_ne_zero.mpr (fun e ↦ w (by rw [← e,neg_sq,sub_self]))
  simp only [symmetric,pole,zero_sub]
  field_simp
  ring

public lemma atom_even (o : x ≠ 0) (l : 2*‖z‖ ≤ ‖x‖) (y : ℂ) :
    ‖symmetric (pole x y) z - pole x y 0‖ ≤
    16*(1+‖y‖*‖x‖)*‖z‖^2/‖x‖^4 := by
  obtain ⟨h,v⟩ := separation o l
  have w := norm_pos_iff.mpr o
  have e := norm_sub_le (3*x^2) (z^2)
  rw [norm_mul,Complex.norm_ofNat,norm_pow,norm_pow] at e
  have d : ‖3*x^2-z^2‖ ≤ 4*‖x‖^2 := by
    linarith only [e,pow_le_pow_left₀ (by positivity) l 2,sq_nonneg ‖x‖]
  rw [atom_eq o l]
  apply (norm_sub_le _ _).trans
  simp only [norm_div,norm_mul,norm_pow]
  have k : ‖z‖^2 * ‖3*x^2-z^2‖ / (‖x‖^2 * ‖x^2-z^2‖^2) ≤
      16*‖z‖^2 / ‖x‖^4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul d (pow_le_pow_left₀ (sq_nonneg _) h 2) (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg ‖z‖)]
  have j : ‖y‖ * ‖z‖^2 / (‖x‖ * ‖x^2-z^2‖) ≤ 2*‖y‖*‖x‖*‖z‖^2/‖x‖^4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h
      (show 0 ≤ ‖y‖*‖z‖^2*‖x‖^2 by positivity)]
  apply (add_le_add k j).trans
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [show 0 ≤ ‖y‖*‖x‖*‖z‖^2 by positivity]

end Weight

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
