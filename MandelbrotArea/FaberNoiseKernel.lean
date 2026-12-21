module

public import MandelbrotArea.FaberReturnRecurrence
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
# Poisson mass in the boundary and interior angular variables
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

@[expose] public def smooth (R : ℝ) (G : ℂ → ℝ) (w : ℂ) :=
  circleAverage (fun z ↦ poissonKernel 0 w z * G z) 0 R

public lemma inside (e : w ∈ sphere 0 s) (t : s < R) : w ∈ ball 0 R :=
  mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp e).trans_lt t)

public lemma distinct (u : w ∈ ball 0 R) (v : z ∈ sphere 0 R) : z-w ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h] at v
  exact (mem_ball_zero_iff.mp u).ne (mem_sphere_zero_iff_norm.mp v)

public lemma positivity_kernel (u : w ∈ ball 0 R) (v : z ∈ sphere 0 R) :
    0 ≤ poissonKernel 0 w z := by
  simp only [poissonKernel_def,sub_zero]
  exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (_root_.norm_nonneg _)
    ((mem_ball_zero_iff.mp u).le.trans_eq (mem_sphere_zero_iff_norm.mp v).symm) 2))
    (sq_nonneg _)

public lemma kernel_cont (u : w ∈ ball 0 R) :
    ContinuousOn (poissonKernel 0 w) (sphere 0 R) := by
  simp only [funext (poissonKernel_def 0 w),sub_zero]
  exact (continuousOn_id.norm.pow 2 |>.sub continuousOn_const).div
    ((continuousOn_id.sub continuousOn_const).norm.pow 2)
    (fun _ m ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (distinct u m)))

public lemma kernel_mass (u : w ∈ ball 0 R) :
    circleAverage (poissonKernel 0 w) 0 R = 1 := by
  have h : DiffContOnCl ℂ (fun _ : ℂ ↦ (1:ℂ)) (ball 0 R) := diffContOnCl_const
  have e := congrArg Complex.re (h.circleAverage_poissonKernel_smul u)
  have p : 0 ≤ R := (_root_.norm_nonneg w).trans (mem_ball_zero_iff.mp u).le
  have a : CircleIntegrable (poissonKernel 0 w • (fun _ ↦ (1:ℂ))) 0 R :=
    ((kernel_cont u).smul continuousOn_const).circleIntegrable p
  rw [show Complex.re = ⇑Complex.reCLM from rfl,← Complex.reCLM.circleAverage_comp_comm a] at e
  simpa [comp_def,Complex.real_smul] using e

public lemma flipped (p : 0 ≤ s) (v : z ∈ sphere 0 R) (q : s < R) :
    circleAverage (fun w ↦ poissonKernel 0 w z) 0 s = 1 := by
  let A (w : ℂ) := (z+w)/(z-w)
  have h : AnalyticOnNhd ℂ A (closedBall 0 s) :=
    fun _ t ↦ (analyticAt_const.add analyticAt_id).div
      (analyticAt_const.sub analyticAt_id) (distinct (closedBall_subset_ball q t) v)
  have E : (fun w ↦ poissonKernel 0 w z) = Complex.reCLM ∘ A := by
    funext w
    simp only [poissonKernel_eq_re_herglotzRieszKernel,comp_apply,
      herglotzRieszKernel_def,sub_zero,A,Complex.reCLM_apply]
  have y := norm_pos_iff.mp ((p.trans_lt q).trans_eq (mem_sphere_zero_iff_norm.mp v).symm)
  rw [E,Complex.reCLM.circleAverage_comp_comm
    ((h.continuousOn.mono sphere_subset_closedBall).circleIntegrable p),Faber.mean p h]
  simp only [A,add_zero,sub_zero,div_self y,Complex.reCLM_apply,Complex.one_re]
end Noise
end
end MandelbrotArea.Faber
