module

public import MandelbrotArea.QuadBandMoment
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
# A lower bound for cancellation from a transverse projection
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

@[expose] public def symmetric (F : ℂ → ℂ) (z : ℂ) := (F z + F (-z))/2
@[expose] public def skew (F : ℂ → ℂ) (z : ℂ) := (F z - F (-z))/2

public lemma unit (e : 0 ≤ ε) (l : 8*ε ≤ 1) (m : v.re = 0) (t : ‖v‖ ≤ 8*ε) :
    ‖((1-(8*ε)^2:ℝ):ℂ) + v‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  have a := pow_le_pow_left₀ (norm_nonneg _) t 2
  rw [Complex.sq_norm,Complex.normSq_apply,m] at a
  have u := pow_le_pow_left₀ (show 0 ≤ 8*ε by positivity) l 2
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.ofReal_re,m,Complex.add_im,Complex.ofReal_im,zero_add,add_zero]
  nlinarith only [a,mul_nonneg (sq_nonneg (8*ε)) (sub_nonneg.mpr u)]

public lemma projection (e : 0 ≤ ε) (l : 8*ε ≤ 1) (m : v.re = 0)
    (t : ‖v‖ ≤ 8*ε) (d : ‖symmetric F z-1‖ ≤ ε) :
    2 * (v*skew F z).re ≤ Cutoff.loss F z + 257*ε^2 := by
  let s := 1 - (8*ε)^2
  have pair (x y : ℂ) (h : ‖x‖ ≤ 1) : (x*y).re ≤ ‖y‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  have h₁ : (((s:ℂ)+v)*F z).re ≤ ‖F z‖ := pair _ _ (unit e l m t)
  have h₂ : (((s:ℂ)+ -v)*F (-z)).re ≤ ‖F (-z)‖ :=
    pair _ _ (unit e l (by simp [m]) (by rwa [norm_neg]))
  have a : 2*(((s:ℂ)*symmetric F z).re) + 2*(v*skew F z).re ≤ ‖F z‖+‖F (-z)‖ := by
    have u : (s+v)*F z + (s+ -v)*F (-z) =
        (s*symmetric F z + v*skew F z) + (s*symmetric F z + v*skew F z) := by
      unfold symmetric skew
      ring
    have a := add_le_add h₁ h₂
    rw [← Complex.add_re,u,Complex.add_re,Complex.add_re] at a
    linarith only [a]
  have w := pow_le_pow_left₀ (norm_nonneg _) d 2
  have k : ‖symmetric F z - 1‖^2 = ‖symmetric F z‖^2 - 2*(symmetric F z).re + 1 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.one_re,
      Complex.sub_im,Complex.one_im]
    ring
  rw [k] at w
  have y : (symmetric F z).re ≤ 2 := by
    have f := norm_sub_norm_le (symmetric F z) 1
    rw [norm_one] at f
    linarith only [Complex.re_le_norm (symmetric F z),d,l,f]
  have b : ‖F z+F (-z)‖ = 2 * ‖symmetric F z‖ := by
    rw [symmetric,norm_div,Complex.norm_two]
    ring
  unfold Cutoff.loss
  rw [b]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at a
  unfold s at a
  linarith only [a,w,sq_nonneg (‖symmetric F z‖-1),
    mul_le_mul_of_nonneg_left y (sq_nonneg ε)]

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
