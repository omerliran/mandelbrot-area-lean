module

public import MandelbrotArea.FaberNoiseClip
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
# Pointwise product comparison using only the later log error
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

@[expose] public def toll (k : ℕ) := span k / (Return.target k)^3
@[expose] public def pair (k i j : ℕ) (z : ℂ) := shortLog k i z * shortLog k j z

public lemma toll_pos (k : ℕ) : 0 < toll k := div_pos (span_pos k) (pow_pos (positive _) _)

public lemma square_bound (k : ℕ) (x : ℝ) :
    x/Return.target k * span k ≤ span k * Return.target k + toll k * x^2 := by
  have e := positive k
  rw [toll]
  field_simp
  rw [mul_comm (span k)]
  apply mul_le_mul_of_nonneg_right _ (span_pos k).le
  nlinarith [sq_nonneg (x-(Return.target k)^2),sq_nonneg x,
    sq_nonneg ((Return.target k)^2)]

public lemma product (k i j : ℕ) (z w : ℂ) :
    pair k i j z ≤ shortLog k i w * phase j z + span k * error k j z +
      (span k * Return.target k + toll k * ‖wave i z-wave i w‖^2) := by
  have a := (le_abs_self ((shortLog k i z-shortLog k i w)*shortLog k j z))
  rw [abs_mul] at a
  have u := (a.trans (mul_le_mul (short_lip ..) (short_bound ..) (abs_nonneg _)
    (div_nonneg (_root_.norm_nonneg _) (positive _).le))).trans (square_bound ..)
  have b := (le_abs_self (shortLog k i w * (shortLog k j z-phase j z)))
  rw [abs_mul] at b
  have v := b.trans (mul_le_mul_of_nonneg_right (short_bound ..) (abs_nonneg _))
  rw [pair,error]
  linarith only [u,v]

public lemma modulus_pos (n : ℕ) {x : ℝ × ℂ} (h : x ∈ domain) : 0 < modulus n x :=
  mul_pos (pow_pos (lt_of_lt_of_le (by norm_num) h.1.1) _)
    (norm_pos_iff.mpr (safe_critical h.2 _))

public lemma wave_cont (n : ℕ) (b : R < 1) :
    ContinuousOn (wave n) (sphere 0 R) :=
  (regular n).continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball b))

public lemma short_cont (k n : ℕ) (b : R < 1) :
    ContinuousOn (shortLog k n) (sphere 0 R) :=
  (cut_cont k).comp_continuousOn (wave_cont n b).norm

public lemma phase_cont (n : ℕ) (b : R < 1) :
    ContinuousOn (phase n) (sphere 0 R) :=
  (wave_cont n b).norm.log fun _ e ↦ norm_ne_zero_iff.mpr
    (wave_ne n (closedBall_subset_ball b (sphere_subset_closedBall e)))

public lemma pair_cont (k i j : ℕ) (b : R < 1) :
    ContinuousOn (pair k i j) (sphere 0 R) :=
  (short_cont k i b).mul (short_cont k j b)

public lemma error_cont (k j : ℕ) (b : R < 1) :
    ContinuousOn (error k j) (sphere 0 R) :=
  ((short_cont k j b).sub (phase_cont j b)).abs
end Noise
end
end MandelbrotArea.Faber
