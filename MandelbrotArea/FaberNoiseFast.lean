module

public import MandelbrotArea.FaberNoiseDisplacement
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
# Uniform attenuation of the later logarithm below its natural radius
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

@[expose] public def phase (n : ℕ) (z : ℂ) := log ‖wave n z‖

public lemma harmonic (q : R < 1) (n : ℕ) : HarmonicOnNhd (phase n) (closedBall 0 R) :=
  fun _ h ↦ ((regular n) _ (closedBall_subset_ball q h)).harmonicAt_log_norm
    (wave_ne n (closedBall_subset_ball q h))

public lemma ray_formula (e : z ∈ punctured) : ray' 2 z = param z := by
  rw [ray',ray_eq_pray e.1,inv_coe (div_ne_zero (show z ≠ 0 from e.2)
    (pray_ne_zero e.1)),toComplex_coe,← reciprocal,inv_inv]

public lemma outside (v : w ≠ 0) (p : ‖w‖ ≤ 1/64) (b : ‖c‖ ≤ 8) :
    ‖w* ((superF 2).ray c w).toComplex - 1‖ ≤ 4*‖w‖ := by
  have t : ‖w‖ < rinv 4⁻¹ c / 4 := by
    rw [lt_div_iff₀ (by norm_num),lt_rinv]
    exact ⟨by linarith only [p],by nlinarith [p,b,_root_.norm_nonneg c]⟩
  have u := mul_le_mul_of_nonneg_right (sray_le (d:=2) t) (_root_.norm_nonneg w)
  rwa [← norm_mul,sub_mul,inv_mul_cancel₀ v,mul_comm _ w] at u

public lemma flat (e : z ∈ punctured) (l : 1/2 ≤ ‖z‖) (b : ‖z‖^(2^n) ≤ 1/64) :
    ‖wave n z-1‖ ≤ 4 * ‖z‖^(2^n) := by
  have v : z ≠ 0 := e.2
  rw [wave,cascade,ite_eq_right v,ray_formula e,← norm_pow]
  exact outside (pow_ne_zero _ v) (by rw [norm_pow];exact b) (exterior_bound e l)

public lemma small_log (e : ‖z-1‖ ≤ r) (t : r ≤ 1/2) :
    |log ‖z‖| ≤ 2*r := by
  have l := norm_sub_norm_le 1 z
  have b := norm_sub_norm_le z 1
  rw [norm_one,norm_sub_rev] at l
  rw [norm_one] at b
  have h : 0 < ‖z‖ := by linarith only [l,e,t]
  have y : ‖z‖⁻¹ ≤ 1+2*r := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith [l,e,t,_root_.norm_nonneg (z-1)]
  rw [abs_le]
  constructor
  · linarith only [y,Real.one_sub_inv_le_log_of_pos h]
  · linarith only [b,e,Real.log_le_sub_one_of_pos h,_root_.norm_nonneg (z-1)]

public theorem attenuation (e : z ∈ punctured) (l : 1/2 ≤ ‖z‖)
    (b : ‖z‖^(2^n) ≤ 1/64) :
    |phase n z| ≤ 8 * ‖z‖^(2^n) := by
  have t := small_log (flat e l b) (by linarith only [b])
  exact t.trans_eq (by ring)
end Noise
end
end MandelbrotArea.Faber
