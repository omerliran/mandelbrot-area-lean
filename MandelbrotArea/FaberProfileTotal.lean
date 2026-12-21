module

public import MandelbrotArea.FaberProfileIntegral
public import MandelbrotArea.FaberChartInterior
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
# A finite total integral over the Mandelbrot set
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

@[expose] public def totalNorm := ∑' m, normCost m
@[expose] public def totalOrbit := ∑' m, orbitCost m

public lemma sum_norm : Summable normCost :=
  .of_nonneg_of_le norm_nonneg (fun m ↦ le_add_of_nonneg_right (orbit_nonneg m))
    group_sum.summable

public lemma sum_orbit : Summable orbitCost :=
  .of_nonneg_of_le orbit_nonneg (fun m ↦ le_add_of_nonneg_left (norm_nonneg m))
    group_sum.summable

public theorem split_sum : totalNorm + totalOrbit = (total+volumeSum)/2 := by
  rw [totalNorm,totalOrbit,← sum_norm.tsum_add sum_orbit,group_sum.tsum_eq]

public lemma split_bound : totalNorm + totalOrbit ≤ 1 := by
  have t : volumeSum ≤ total := by
    rw [total,summable_weights.tsum_prod]
    apply size_summable.tsum_le_tsum _ summable_weights.prod
    intro m
    simp only [weights,Layers.moment,tsum_mul_left]
    exact le_mul_of_one_le_left (tsum_nonneg fun _ ↦ sq_nonneg _) (by simp)
  rw [split_sum]
  linarith only [t,total_le]

@[expose] public def field (m : ℕ) := density (polynomial (m+1))
@[expose] public def response (c : ℂ) := ∑' m, field m c

public lemma field_hasSum :
    HasSum (fun m ↦ ∫ c in MandelbrotArea.M, field m c) (π*totalOrbit) := by
  apply (sum_orbit.hasSum.mul_left π).congr_fun
  intro m
  rw [orbitCost,mass,mul_div_cancel₀ _ Real.pi_pos.ne']
  rfl

public lemma field_integrable (m : ℕ) :
    Integrable (field m) (volume.restrict MandelbrotArea.M) :=
  Pieces.full_finite (polynomial_analytic (m+1))

public theorem response_integral :
    ∫ c in MandelbrotArea.M, response c = π*totalOrbit := by
  have a : Summable (fun m ↦ ∫ c in MandelbrotArea.M, ‖field m c‖) := by
    simp only [field,density,Real.norm_of_nonneg (sq_nonneg _)]
    exact field_hasSum.summable
  exact (hasSum_integral_of_summable_integral_norm field_integrable a).unique field_hasSum
end Profile
end
end MandelbrotArea.Faber
