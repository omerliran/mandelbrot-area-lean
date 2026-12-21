module

public import MandelbrotArea.FaberTypicalSubsequence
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
# Interpolation between consecutive sixth powers for increasing sums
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

public lemma sample_ratio :
    Tendsto (fun k : ℕ ↦ (↑(k^6:ℕ):ℝ) / (↑((k+1)^6:ℕ):ℝ)) atTop (𝓝 1) := by
  have a := (tendsto_const_nhds (x:=(1:ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [sub_zero] at a
  have v := a.pow 6
  rw [one_pow] at v
  refine v.congr fun k ↦ ?_
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, ← div_pow]
  congr 1
  field_simp
  ring

public theorem interpolate {F : ℕ → ℝ} (p : ∀ n, 0 ≤ F n) (h : Monotone F)
    (b : Tendsto (fun k : ℕ ↦ F (k^6) / (↑(k^6:ℕ):ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ F n / n) atTop (𝓝 1) := by
  let a := Nat.nthRoot 6
  have u : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [eventually_ge_atTop (k^6)] with n e
    exact (Nat.le_nthRoot_iff (by decide : 6 ≠ 0)).mpr e
  have lb := (b.mul sample_ratio).comp u
  have ub := ((b.comp (tendsto_add_atTop_nat 1)).div sample_ratio one_ne_zero).comp u
  rw [one_mul] at lb
  rw [div_one] at ub
  have d (n : ℕ) : a n ^ 6 ≤ n :=
    Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  have e (n : ℕ) : n ≤ (a n + 1)^6 := (Nat.lt_pow_nthRoot_add_one (by decide) n).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lb ub ?_ ?_
  · filter_upwards [u.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n g l
    simp only [comp_apply]
    rw [div_mul_div_cancel₀ (by positivity : (↑(a n ^ 6 : ℕ):ℝ) ≠ 0)]
    exact div_le_div₀ (p n) (h (d n)) (by positivity) (by exact_mod_cast e n)
  filter_upwards [u.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n g l
  simp only [comp_apply,Pi.div_apply]
  rw [div_div_div_cancel_right₀ (by positivity : (↑((a n + 1)^6:ℕ):ℝ) ≠ 0)]
  exact div_le_div₀ (p _) (h (e n)) (by positivity) (by exact_mod_cast d n)
end Typical
end
end MandelbrotArea.Faber
