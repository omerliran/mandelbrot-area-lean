module

public import MandelbrotArea.FaberTypicalLaw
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

import Mathlib.Analysis.PSeries

public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Lyapunov exponent of the critical value for almost every external angle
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
namespace Typical
open Noise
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

open Periods (dyn dyn_succ Expanding)

public lemma regular_dyn (h : c ∈ Return.safe) (n : ℕ) : dyn c n ≠ 0 := by
  induction n with
  | zero => simp [dyn,Periods.orbit]
  | succ n ih =>
    rw [dyn_succ]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (safe_critical h n)) ih

public lemma log_derivative (h : land θ ∈ Return.safe) (n : ℕ) :
    log ‖dyn (land θ) n‖ = n * log 2 + uncut n θ := by
  induction n with
  | zero => simp [uncut,dyn,Periods.orbit]
  | succ n ih =>
    have p := (norm_pos_iff.mpr (safe_critical h n)).ne'
    have q := (norm_pos_iff.mpr (regular_dyn h n)).ne'
    rw [dyn_succ,norm_mul,norm_mul,Complex.norm_ofNat,Real.log_mul
      (mul_ne_zero (by norm_num) p) q,Real.log_mul (by norm_num) p,ih]
    simp only [Nat.cast_succ,uncut, Finset.sum_range_succ,depth,visit]
    ring

/-- The Lyapunov exponent of the critical value for harmonic-typical parameters. -/
public theorem exponent : ∀ᵐ θ ∂volume.restrict angles,
    Tendsto (fun n : ℕ ↦ log ‖dyn (land θ) n‖ / n) atTop (𝓝 (log 2)) := by
  filter_upwards [law,safe_land] with θ a h
  have v := (tendsto_const_nhds (x:=log 2)).add a
  rw [add_zero] at v
  refine v.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n g
  rw [log_derivative h,add_div,mul_div_cancel_left₀ _ (by positivity)]

public theorem growth : ∀ᵐ θ ∂volume.restrict angles, ∀ r : ℝ, 0 < r → r < 2 →
    ∀ᶠ n : ℕ in atTop, r^n < ‖dyn (land θ) n‖ := by
  filter_upwards [exponent,safe_land] with θ b h r p q
  filter_upwards [b.eventually_const_lt (Real.log_lt_log p q),eventually_gt_atTop 0] with n e g
  apply (Real.log_lt_log_iff (pow_pos p n) (norm_pos_iff.mpr (regular_dyn h n))).mp
  rw [Real.log_pow,mul_comm]
  exact (lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp e

public theorem collet_eckmann :
    ∀ᵐ θ ∂volume.restrict angles, Expanding (land θ) := by
  filter_upwards [growth] with θ g
  exact ⟨3/2,by norm_num,(g _ (by norm_num) (by norm_num)).mono fun _ h ↦ h.le⟩
end Typical
end
end MandelbrotArea.Faber
