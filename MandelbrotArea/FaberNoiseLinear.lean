module

public import MandelbrotArea.FaberNoisePreserve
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
# Order, linearity, and harmonic reproduction for disk means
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

public lemma smooth_mono (u : w ∈ ball 0 R) (h : ContinuousOn G (sphere 0 R))
    (e : ContinuousOn H (sphere 0 R)) (t : ∀ z ∈ sphere 0 R, G z ≤ H z) :
    smooth R G w ≤ smooth R H w := by
  have p := (_root_.norm_nonneg w).trans (mem_ball_zero_iff.mp u).le
  refine Real.circleAverage_mono (((kernel_cont u).mul h).circleIntegrable p)
    (((kernel_cont u).mul e).circleIntegrable p) ?_
  rw [abs_of_nonneg p]
  exact fun z a ↦ mul_le_mul_of_nonneg_left (t z a) (positivity_kernel u a)

public lemma smooth_add (u : w ∈ ball 0 R) (h : ContinuousOn G (sphere 0 R))
    (e : ContinuousOn H (sphere 0 R)) :
    smooth R (fun z ↦ G z + H z) w = smooth R G w + smooth R H w := by
  have p := (_root_.norm_nonneg w).trans (mem_ball_zero_iff.mp u).le
  simp only [smooth,mul_add]
  exact Real.circleAverage_fun_add (((kernel_cont u).mul h).circleIntegrable p)
    (((kernel_cont u).mul e).circleIntegrable p)

public lemma smooth_sub (u : w ∈ ball 0 R) (h : ContinuousOn G (sphere 0 R))
    (e : ContinuousOn H (sphere 0 R)) :
    smooth R (fun z ↦ G z - H z) w = smooth R G w - smooth R H w := by
  have p := (_root_.norm_nonneg w).trans (mem_ball_zero_iff.mp u).le
  simp only [smooth,mul_sub]
  exact Real.circleAverage_fun_sub (((kernel_cont u).mul h).circleIntegrable p)
    (((kernel_cont u).mul e).circleIntegrable p)

public lemma smooth_mul (R : ℝ) (G : ℂ → ℝ) (w : ℂ) (b : ℝ) :
    smooth R (fun z ↦ b*G z) w = b*smooth R G w := by
  have e : (fun z ↦ poissonKernel 0 w z * (b*G z)) =
      fun z ↦ b • (poissonKernel 0 w z * G z) :=
    funext fun _ ↦ by rw [smul_eq_mul,mul_left_comm]
  rw [smooth,e,Real.circleAverage_fun_smul,smul_eq_mul,smooth]

public lemma smooth_const (u : w ∈ ball 0 R) (b : ℝ) :
    smooth R (fun _ ↦ b) w = b := by
  have e : (fun z ↦ poissonKernel 0 w z * b) = fun z ↦ b • poissonKernel 0 w z :=
    funext fun _ ↦ by rw [smul_eq_mul,mul_comm]
  rw [smooth,e,Real.circleAverage_fun_smul,kernel_mass u,smul_eq_mul,mul_one]

public lemma reproduce (u : w ∈ ball 0 R) (h : HarmonicOnNhd G (closedBall 0 R)) :
    smooth R G w = G w :=
  h.circleAverage_poissonKernel_smul u
end Noise
end
end MandelbrotArea.Faber
