module

public import MandelbrotArea.QuadFlightCharge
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
# A small phase deficit somewhere on each sufficiently large test disk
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
namespace Flight
open Punctures
variable {d₀ : ℝ} {p : ℕ} {ϕ ψ : ℂ → ℝ}
public theorem witness (b : Budget c 0 F X) (e : ‖c‖ ≤ 2)
    (r₀ : 0 < r) (u₀ : u ≠ 0) (d : 4*X < r^2*π*δ)
    (h : Tower c p (ball (u*x) (‖u‖*r))) :
    ∃ z ∈ ball x r, deficit (u^2*F (u*z))
      (u^2*((mulAt c (u*z) p)^2*F ((quad c)^[p] (u*z)))) < δ := by
  have v := norm_pos_iff.mpr u₀
  obtain ⟨k,y⟩ := h.estimate b e
  by_contra! g
  have l : (∫ _z in ball (u*x) (‖u‖*r), δ/‖u‖^2) ≤ 4*X := by
    apply le_trans _ y
    refine setIntegral_mono_on (integrableOn_const measure_ball_ne_top) k measurableSet_ball ?_
    intro w m
    have i : w/u ∈ ball x r := by
      rw [mem_ball,dist_eq_norm,div_sub' u₀,norm_div,div_lt_iff₀ v,mul_comm r]
      simpa only [mem_ball,dist_eq_norm] using m
    have j := g _ i
    rw [mul_div_cancel₀ _ u₀,homogeneous,norm_pow] at j
    apply le_trans _ (telescope c F p w)
    rw [div_le_iff₀ (sq_pos_of_pos v),mul_comm]
    exact j
  rw [setIntegral_const,smul_eq_mul,measureReal_def,Complex.volume_ball,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),
    ENNReal.coe_toReal] at l
  apply d.not_ge
  change (‖u‖*r)^2*π*(δ/‖u‖^2) ≤ 4*X at l
  convert l using 1
  field_simp

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
