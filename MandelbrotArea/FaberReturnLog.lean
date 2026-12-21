module

public import MandelbrotArea.FaberReturnBoundary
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
# Exact logarithmic means and exponentially small truncation errors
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

public lemma many_ne (n : ℕ) (u : z ∈ ball (0:ℂ) 1) :
    many (roots n 0) z ≠ 0 := by
  by_cases e : z = 0
  · rw [e,many_at];exact one_ne_zero
  rw [many_value e,factorization,sub_zero]
  exact mul_ne_zero (pow_ne_zero _ e) (Visits.LocalSize.no_zero (safe_exterior ⟨u,e⟩) n)

public lemma single_exact (p : 0 < r) (q : r < 1) (n : ℕ) :
    circleAverage (single n 0) 0 r = -(degree n * log r) := by
  have a := (many_analytic (roots n 0)).mono (incl p q)
  have b := (a.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  rw [← Real.circleAverage_congr_codiscreteWithin (on_circle p q n 0) p.ne',
    Real.circleAverage_fun_sub b (circleIntegrable_const ..),Real.circleAverage_const,
    a.circleAverage_log_norm_of_ne_zero (fun _ e ↦ many_ne _ (incl p q e)),
    many_at,norm_one,Real.log_one,zero_sub]

@[expose] public def visit (n : ℕ) (θ : ℝ) := critical n (land θ)
@[expose] public def depth (n : ℕ) (θ : ℝ) := log ‖visit n θ‖
@[expose] public def clippedDepth (n k : ℕ) (θ : ℝ) := clip (target k) (visit n θ)

public lemma log_cont (n : ℕ) :
    ContinuousOn (fun c ↦ log ‖critical n c‖) safe :=
  (critical_entire n).continuous.continuousOn.norm.log
    (fun _ e ↦ norm_ne_zero_iff.mpr (safe_critical e n))

public lemma depth_integrable (n : ℕ) : IntegrableOn (depth n) angles :=
  along_integrable (log_cont n)

public lemma clipped_integrable (n k : ℕ) : IntegrableOn (clippedDepth n k) angles :=
  along_integrable ((clip_cont (positive k)).comp (critical_entire n).continuous).continuousOn

public lemma log_limit : Tendsto log (𝓝[<] (1:ℝ)) (𝓝 0) := by
  simpa only [Real.log_one] using (Real.continuousAt_log one_ne_zero).continuousWithinAt
    (s:=Iio (1:ℝ)) |>.tendsto

public theorem zero_mean (n : ℕ) : (∫ θ in angles, depth n θ) = 0 := by
  have h := (log_limit.const_mul (degree n)).neg.const_mul (2*π)
  rw [mul_zero,neg_zero,mul_zero] at h
  apply tendsto_nhds_unique (boundary_limit (log_cont n))
  refine h.congr' (Dynamical.radii.mono fun r e ↦ ?_)
  rw [← single_exact e.1 e.2,← angular_integral]
  simp only [single,Harmonic.approach,sub_zero]

public theorem clipped_mean (n k : ℕ) :
    (∫ θ in angles, clippedDepth n k θ) ≤ 2*π*loss k := by
  have h := (tendsto_const_nhds (x:=loss k) |>.sub
    (log_limit.const_mul (degree n))).const_mul (2*π)
  rw [mul_zero,sub_zero] at h
  exact le_of_tendsto_of_tendsto (boundary_limit
    ((clip_cont (positive k)).comp (critical_entire n).continuous).continuousOn) h
      (near_edge.mono fun _ e ↦ radial_estimate e.1 e.2 n k)
end Return
end
end MandelbrotArea.Faber
