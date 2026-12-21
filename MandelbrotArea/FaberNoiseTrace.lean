module

public import MandelbrotArea.FaberNoiseAverage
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
# Removing the upper cutoff and controlling the lower one at the boundary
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

@[expose] public def bill (k n : ℕ) (θ : ℝ) := clippedDepth n k θ - depth n θ
@[expose] public def jointCost (k i j : ℕ) (θ : ℝ) :=
  clippedDepth i k θ * clippedDepth j k θ

public lemma trace_eq (e : land θ ∈ M) (k n : ℕ) :
    cutLog k (modulus n (1,land θ)) = clippedDepth n k θ := by
  rw [modulus_one,cutLog,cap,min_eq_right (show ‖visit n θ‖ ≤ 2 from critical_bound e n)]
  rfl

public lemma trace_bound (e : land θ ∈ M) (k n : ℕ) : |clippedDepth n k θ| ≤ span k :=
  (trace_eq e k n).symm ▸ cut_bound k _

public lemma bill_nonneg (e : land θ ∈ Return.safe) (k n : ℕ) : 0 ≤ bill k n θ :=
  sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr (safe_critical e _)) (le_max_right _ _))

public lemma bill_integrable (k n : ℕ) : IntegrableOn (bill k n) angles :=
  (clipped_integrable n k).sub (depth_integrable n)

public lemma bill_mean (k n : ℕ) :
    (∫ θ in angles, bill k n θ) ≤ 2*π*loss k := by
  unfold bill
  rw [integral_sub (clipped_integrable _ _) (depth_integrable _),zero_mean,sub_zero]
  exact clipped_mean n k

public lemma joint_integrable (k i j : ℕ) : IntegrableOn (jointCost k i j) angles :=
  along_integrable (G:=fun c ↦ clip (Return.target k) (critical i c) *
    clip (Return.target k) (critical j c))
    (((clip_cont (positive k)).comp (critical_entire i).continuous).mul
      ((clip_cont (positive k)).comp (critical_entire j).continuous)).continuousOn

public lemma pair_limit (k i j : ℕ) :
    Tendsto (fun r ↦ 2*π*circleAverage (pair k i j) 0 r) (𝓝[<] 1)
      (𝓝 (∫ θ in angles, jointCost k i j θ)) := by
  let F (x : ℝ × ℂ) := cutLog k (modulus i x) * cutLog k (modulus j x)
  have e : Continuous F :=
    ((cut_cont k).comp (modulus_cont i)).mul ((cut_cont k).comp (modulus_cont j))
  have a : (∫ θ in angles, jointCost k i j θ) = ∫ θ in angles, F (1,land θ) := by
    refine integral_congr_ae ?_
    filter_upwards [membership] with θ m
    dsimp only [jointCost,F]
    rw [trace_eq m,trace_eq m]
  rw [a]
  refine pass_circle e.continuousOn (fun z u ↦ ?_)
  rw [pair,shortLog,shortLog,modulus_eq i u,modulus_eq j u]

public lemma error_limit (k n : ℕ) :
    Tendsto (fun r ↦ 2*π*circleAverage (error k n) 0 r) (𝓝[<] 1)
      (𝓝 (∫ θ in angles, bill k n θ)) := by
  let F (x : ℝ × ℂ) := |cutLog k (modulus n x) - log (modulus n x)|
  have e : ContinuousOn F domain :=
    ((((cut_cont k).comp (modulus_cont n)).continuousOn).sub
      ((modulus_cont n).continuousOn.log (fun _ a ↦ (modulus_pos n a).ne'))).abs
  have a : (∫ θ in angles, bill k n θ) = ∫ θ in angles, F (1,land θ) := by
    refine integral_congr_ae ?_
    filter_upwards [membership,safe_land] with θ m u
    dsimp only [F]
    rw [trace_eq m,modulus_one]
    exact (abs_of_nonneg (bill_nonneg u k n)).symm
  rw [a]
  refine pass_circle e (fun z u ↦ ?_)
  rw [error,shortLog,phase,modulus_eq n u]
end Noise
end
end MandelbrotArea.Faber
