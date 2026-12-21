module

public import MandelbrotArea.FaberHarmonicMean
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
public import Ray.Koebe.Gronwall
public import Ray.Multibrot.RayBound
public import Ray.Multibrot.Rinv
public import Ray.Dynamics.Postcritical
public import Ray.Multibrot.Postcritical
public import MandelbrotArea.RayMotion

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The table deficiency equals the average filled Julia area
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
open Profile
namespace Harmonic
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

public theorem angular_identity (m : ℕ) :
    (∫ θ in angles, trace m θ) = 2*π*∑' j, weights (m,j) := by
  have t : Tendsto (fun r ↦ ∑' j, damp r (m,j)) (𝓝[<] 1)
      (𝓝 (∑' j, weights (m,j))) := by
    refine tendsto_tsum_of_dominated_convergence (f:=fun r j ↦ damp r (m,j))
      (summable_weights.prod_factor m) (fun j ↦ ?_)
      (Dynamical.radii.mono fun r u j ↦ damp_bound u.1.le u.2.le (m,j))
    have h : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa only [damp,one_pow,mul_one] using ((h.pow 2).pow j).const_mul (weights (m,j))
  apply tendsto_nhds_unique (angular_limit m)
  refine (t.const_mul (2*π)).congr' (Dynamical.radii.mono fun r u ↦ ?_)
  dsimp only
  rw [angular_integral,(term_mean u.1.le u.2 m).tsum_eq]

public lemma integrals :
    HasSum (fun m ↦ ∫ θ in angles, trace m θ) (2*π*total) := by
  have h : HasSum (fun m ↦ ∑' j, weights (m,j)) total :=
    summable_weights.hasSum.prod_fiberwise (fun m ↦ (summable_weights.prod_factor m).hasSum)
  exact (h.mul_left _).congr_fun angular_identity

public theorem angular_total :
    (∫ θ in angles, traceSum θ) = 2*π*total := by
  have s : Summable fun m ↦ ∫ θ in angles, ‖trace m θ‖ := by
    simp_rw [Real.norm_of_nonneg (trace_nonneg _ _)]
    exact integrals.summable
  exact (hasSum_integral_of_summable_integral_norm trace_integrable s).unique integrals

public lemma difference : filled =ᵐ[volume.restrict angles] (fun θ ↦ 1-traceSum θ) := by
  filter_upwards [membership] with θ h
  rw [(trace_bounds h).1,sub_sub_cancel]

public lemma filled_integrable : IntegrableOn filled angles :=
  (one_integrable.sub sum_integrable).congr difference.symm

public theorem filled_mass : (∫ θ in angles, filled θ) = 2*π*(1-total) := by
  rw [integral_congr_ae difference,integral_sub one_integrable sum_integrable,
    angular_total,setIntegral_const,smul_eq_mul,angles,Real.volume_real_Ioo,
    max_eq_left (by linarith [Real.pi_pos])]
  ring
end Harmonic
end
end MandelbrotArea.Faber
