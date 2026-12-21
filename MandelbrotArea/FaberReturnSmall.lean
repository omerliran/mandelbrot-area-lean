module

public import MandelbrotArea.FaberReturnLog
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

/-!
# Uniform harmonic measure of close returns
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
namespace Return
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

@[expose] public def drop (n k : ℕ) (θ : ℝ) :=
  clippedDepth n k θ - clippedDepth n (k+1) θ

public lemma monotone (k : ℕ) : target (k+1) ≤ target k := by
  rw [target,target,pow_succ]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

public lemma drop_nonneg (n k : ℕ) (θ : ℝ) : 0 ≤ drop n k θ :=
  sub_nonneg.mpr (Real.log_le_log ((positive _).trans_le (le_max_left _ _))
    (max_le_max (monotone _) le_rfl))

public lemma drop_le (n k : ℕ) :
    (∫ θ in angles, drop n k θ) ≤ 2*π * loss k := by
  have a : depth n ≤ᵐ[volume.restrict angles] clippedDepth n (k+1) := by
    filter_upwards [safe_land] with θ h
    exact Real.log_le_log (norm_pos_iff.mpr (safe_critical h n)) (le_max_right _ _)
  have e := integral_mono_ae (depth_integrable n) (clipped_integrable n (k+1)) a
  rw [zero_mean] at e
  unfold drop
  rw [integral_sub (clipped_integrable n k) (clipped_integrable n (k+1))]
  exact (sub_le_self _ e).trans (clipped_mean _ _)

public lemma drop_eq (e : ‖visit n θ‖ ≤ target (k+1)) :
    drop n k θ = log 4 := by
  rw [drop,clippedDepth,clippedDepth,clip,clip,max_eq_left e,
    max_eq_left (e.trans (monotone _)),target,target,pow_succ,
    Real.log_mul (by positivity) (by positivity),one_div,Real.log_inv]
  ring

@[expose] public def short (n : ℕ) (r : ℝ) := {θ | ‖visit n θ‖ ≤ r}

public theorem close_measure (n k : ℕ) :
    log 4 * (volume.restrict angles).real (short n (target (k+1))) ≤ 2*π*loss k := by
  have a : IntegrableOn (drop n k) angles :=
    (clipped_integrable n k).sub (clipped_integrable n (k+1))
  have b : 0 ≤ᵐ[volume.restrict angles] drop n k :=
    Eventually.of_forall (drop_nonneg n k)
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg b a (log 4)).trans (drop_le n k))
  apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by norm_num))
  refine measureReal_mono (fun θ h ↦ (drop_eq h).ge) ?_
  exact ((measure_mono (subset_univ _)).trans_lt (by
    rw [Measure.restrict_apply_univ,angles,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top)).ne
end Return
end
end MandelbrotArea.Faber
