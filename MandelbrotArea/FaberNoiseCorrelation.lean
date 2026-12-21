module

public import MandelbrotArea.FaberNoiseTrace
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

public import Ray.Multibrot.PotentialLower
public import Mathlib.Analysis.Complex.JensenFormula

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Poisson

/-!
# An exponential upper bound on separated logarithmic products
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
open Periods (critical critical_entire critical_bound critical_eq)
open Real (log)
open Finset (range)
open Block Layers
open Profile
namespace Noise
open Return
open InnerProductSpace
open Harmonic
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Access
open Periods.Renorm.Julia (value_iter)
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open MeromorphicOn

open Periods (attracting attracting_open all_subset)
variable {G H : ℂ → ℝ}

public lemma separation_limit (h : 3 ≤ k) (u : i+10*k ≤ j) :
    (∫ θ in angles, jointCost k i j θ) ≤
      2*π*(17 * span k * Return.target k) + span k*(∫ θ in angles, bill k j θ) := by
  apply le_of_tendsto_of_tendsto (pair_limit k i j)
    (((error_limit k j).const_mul (span k)).const_add _)
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (3:ℝ)/4 < 1)] with r e
  have a := mul_le_mul_of_nonneg_left (radial h e.1 e.2 u) (by positivity : 0 ≤ 2*π)
  refine a.trans_eq ?_
  ring

public lemma target_le (k : ℕ) : Return.target k ≤ Return.loss k := by
  rw [Return.target,Return.loss,div_pow,one_pow]
  exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
    (by positivity : (0:ℝ) < 2^k) (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 4) _)).trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))

public theorem correlation (h : 3 ≤ k) (u : i+10*k ≤ j) :
    (∫ θ in angles, jointCost k i j θ) ≤ 2*π*(18*span k*Return.loss k) := by
  refine (separation_limit h u).trans ?_
  have t := mul_le_mul_of_nonneg_left (bill_mean k j) (span_pos k).le
  have a := mul_le_mul_of_nonneg_left (target_le k)
    (mul_nonneg Real.pi_pos.le (span_pos k).le)
  linarith only [a,t]

public theorem universal (k i j : ℕ) :
    (∫ θ in angles, jointCost k i j θ) ≤ 2*π*(span k)^2 := by
  have a : IntegrableOn (fun _ ↦ (span k)^2) angles volume :=
    integrableOn_const (by rw [angles,Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
  refine (integral_mono_ae (joint_integrable k i j) a ?_).trans_eq ?_
  · filter_upwards [membership] with θ e
    refine (le_abs_self (jointCost k i j θ)).trans ?_
    rw [jointCost,abs_mul,pow_two]
    exact mul_le_mul (trace_bound e k i) (trace_bound e k j) (abs_nonneg _) (span_pos k).le
  rw [setIntegral_const,angles,Real.volume_real_Ioo,max_eq_left (by linarith [Real.pi_pos]),
    smul_eq_mul]
  ring
end Noise
end
end MandelbrotArea.Faber
