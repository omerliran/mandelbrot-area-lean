module

public import MandelbrotArea.FaberTypicalSandwich
public import MandelbrotArea.Expansion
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
# A strong law for critical logarithms under harmonic measure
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

public lemma depth_le_one (h : land θ ∈ M) (a : land θ ∈ Return.safe) (n : ℕ) :
    depth n θ ≤ 1 := by
  have p := norm_pos_iff.mpr (safe_critical a n)
  have b := critical_bound h n
  exact (Real.log_le_sub_one_of_pos p).trans (by linarith only [b])

public lemma monotone_defect (h : land θ ∈ M) (a : land θ ∈ Return.safe) :
    Monotone fun n : ℕ ↦ (n:ℝ) - uncut n θ := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  simp only [uncut,Finset.sum_range_succ,Nat.cast_succ]
  linarith only [depth_le_one h a n]

public theorem law : ∀ᵐ θ ∂volume.restrict angles,
    Tendsto (fun n : ℕ ↦ uncut n θ / n) atTop (𝓝 0) := by
  filter_upwards [on_sixth_powers,membership,safe_land] with θ t h a
  have m := monotone_defect h a
  have p (n : ℕ) : 0 ≤ (n:ℝ) - uncut n θ := by
    simpa only [Nat.cast_zero,uncut,Finset.range_zero,Finset.sum_empty,sub_zero] using
      m (Nat.zero_le n)
  have v := (tendsto_const_nhds (x:=(1:ℝ))).sub t
  rw [sub_zero] at v
  have b : Tendsto (fun k : ℕ ↦ ((↑(k^6:ℕ):ℝ) - uncut (k^6) θ) / (↑(k^6:ℕ):ℝ))
      atTop (𝓝 1) := by
    refine v.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k g
    rw [sub_div,div_self (by positivity)]
  have z := (tendsto_const_nhds (x:=(1:ℝ))).sub (interpolate p m b)
  rw [sub_self] at z
  refine z.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n g
  rw [sub_div,div_self (by positivity),sub_sub_cancel]
end Typical
end
end MandelbrotArea.Faber
