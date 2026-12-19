module

public import MandelbrotArea.QuadHighEnergy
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
# Controlling the error of a single orbit pole on half of its disk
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
open Punctures Prefix Flight.Jet
namespace High
variable {α η ρ : ℝ}
@[expose] public def half (c : ℂ) (n j : ℕ) := ‖critical j c‖/(2*‖critical n c‖)

public lemma away (p : critical n c ≠ 0) (o : critical j c ≠ 0)
    (m : z ∈ ball (0:ℂ) (half c n j)) :
    0 < ‖critical n c*z-critical j c‖ ∧
    ‖critical j c‖ ≤ 2*‖critical n c*z-critical j c‖ := by
  have q := norm_pos_iff.mpr o
  have t := norm_pos_iff.mpr p
  rw [mem_ball_zero_iff,half,lt_div_iff₀ (by positivity)] at m
  have h := norm_sub_norm_le (critical j c) (critical n c*z)
  rw [norm_sub_rev,norm_mul] at h
  constructor <;> linarith only [m,h,q]

public lemma shrink (p : critical n c ≠ 0) (o : critical j c ≠ 0)
    (a : Contacts.Deep c n (2*R)) (v : j < n)
    (h : AnalyticOnNhd ℂ H (ball 0 (half c n j)))
    (w : ∀ z ∈ ball (0:ℂ) (half c n j), ‖H z‖ ≤ 128*K/‖dyn c (j+1)‖) (N : ℕ) :
    Fits H N R (cost K N*atom c n j (N+1)) := by
  have e := norm_pos_iff.mpr o
  have t := norm_pos_iff.mpr p
  have f : R ≤ half c n j := by
    rw [half,le_div_iff₀ (by positivity)]
    linarith only [a j v]
  apply (build (by unfold half; positivity) h w N).mono f
  unfold half cost atom
  rw [show 2/(‖critical j c‖/(2*‖critical n c‖)) =
    4*(‖critical n c‖/‖critical j c‖) by field_simp; ring, mul_pow]
  exact le_of_eq (by ring)

public lemma double (o : 0 < ‖x‖) (u : 0 < ‖z-x‖)
    (q : ‖x‖ ≤ 2*‖z-x‖) (a : ℂ) :
    ‖pole x a z‖ ≤ 4/‖x‖^2 + 2*‖a‖/‖x‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_one,norm_pow,norm_div]
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_left₀ o.le q 2]
  rw [div_le_div_iff₀ u o]
  linarith only [mul_le_mul_of_nonneg_left q (norm_nonneg a)]

end High

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
