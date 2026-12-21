module

public import MandelbrotArea.FaberProfileTotal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

public import Ray.Multibrot.Tail
/-!
# Square summability of all parameter derivatives almost everywhere
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
namespace Profile
open Periods.RadialSum.TracePair.Rotation
open Real (circleAverage)

variable {B F W : ℂ → ℂ} {L p q : ℕ} {Y : ℕ → ℝ}

open Periods.Susceptibility (atOrigin origin_one origin_mul origin_scale)

public lemma field_continuous (m : ℕ) : Continuous (field m) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (polynomial_analytic (m+1) z).deriv.continuousAt.norm.pow 2

/-- This includes the boundary, with no assertion about its area. -/
public theorem typical :
    ∀ᵐ c ∂volume.restrict MandelbrotArea.M,
      Summable (fun m ↦ ‖deriv (polynomial (m+1)) c‖^2) := by
  have v (m : ℕ) : Measurable (fun c ↦ ENNReal.ofReal (field m c)) :=
    (field_continuous m).measurable.ennreal_ofReal
  have a (m : ℕ) : ∫⁻ c in MandelbrotArea.M, ENNReal.ofReal (field m c) =
      ENNReal.ofReal (∫ c in MandelbrotArea.M, field m c) :=
    (ofReal_integral_eq_lintegral_ofReal (field_integrable m)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  have g : (∫⁻ c in MandelbrotArea.M, ∑' m, ENNReal.ofReal (field m c)) ≠ ⊤ := by
    rw [lintegral_tsum fun m ↦ (v m).aemeasurable]
    simp_rw [a]
    rw [← ENNReal.ofReal_tsum_of_nonneg (f:=fun m ↦ ∫ c in MandelbrotArea.M, field m c) (fun m ↦
      integral_nonneg (fun _ ↦ sq_nonneg _)) field_hasSum.summable]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum v) g] with c h
  exact (ENNReal.summable_toReal h.ne).congr fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)

public theorem response_bound :
    ∫ c in MandelbrotArea.M, response c ≤ π := by
  rw [response_integral]
  apply mul_le_of_le_one_right Real.pi_pos.le
  have r : 0 ≤ totalNorm := tsum_nonneg norm_nonneg
  linarith only [split_bound,r]
end Profile
end
end MandelbrotArea.Faber
