module

public import MandelbrotArea.QuadProbeBalance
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
# The loss in transporting the phase through a whole orbit segment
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
/-- This quantity vanishes when the second vector extends the first in
the same direction. -/
@[expose] public def deficit (a b : ℂ) : ℝ := ‖a‖ + ‖b-a‖ - ‖b‖

public lemma nonnegative (a b : ℂ) : 0 ≤ deficit a b := by
  unfold deficit
  linarith only [norm_sub_norm_le b a]

public lemma compose (a b d : ℂ) : deficit a d ≤ deficit a b + deficit b d := by
  have h := norm_add_le (d-b) (b-a)
  rw [sub_add_sub_cancel] at h
  unfold deficit
  linarith only [h]

public lemma homogeneous (a b x : ℂ) :
    deficit (x*a) (x*b) = ‖x‖*deficit a b := by
  simp only [deficit,← mul_sub,norm_mul]
  ring

@[expose] public def localCost (c : ℂ) (F : ℂ → ℂ) (z : ℂ) :=
  deficit (F z) ((2*z)^2*F (quad c z))

@[expose] public def total (c : ℂ) (F : ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  deficit (F z) ((mulAt c z n)^2 * F ((quad c)^[n] z))

@[expose] public def pull (c : ℂ) (i : ℕ) (ϕ : ℂ → ℝ) (z : ℂ) :=
  ‖mulAt c z i‖^2 * ϕ ((quad c)^[i] z)

public lemma telescope (c : ℂ) (F : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    total c F n z ≤ ∑ i ∈ Finset.range n, pull c i (localCost c F) z := by
  induction n with
  | zero => simp [total,mulAt,orbit,deficit]
  | succ n h =>
    rw [Finset.sum_range_succ]
    apply le_trans _ (add_le_add h le_rfl)
    unfold total
    apply (compose _ _ _).trans
    apply add_le_add le_rfl
    rw [mulAt_step,point,iterate_succ_apply',mul_pow,mul_comm ((2 * (quad c)^[n] z)^2),
      mul_assoc,homogeneous,norm_pow]
    exact le_rfl

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
