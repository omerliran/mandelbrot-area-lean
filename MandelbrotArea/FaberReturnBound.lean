module

public import MandelbrotArea.FaberReturnMany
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
# The small-target logarithmic bound is uniform in the critical degree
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

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open MeromorphicOn

public theorem green_sum (u : ‖w‖ ≤ target k) (n : ℕ) :
    ((roots n w).map green).sum ≤ loss k := by
  have a : ∀ c ∈ roots n w, green c ≤ loss k / degree n := by
    intro c h
    rw [le_div_iff₀ (degree_pos _),mul_comm]
    exact green_bound (n:=n) (by rw [root h];exact u)
  refine (List.sum_le_sum (g:=fun _ ↦ loss k / degree n) a).trans_eq ?_
  rw [List.map_const',List.sum_replicate,count,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (degree_pos n).ne'

@[expose] public def single (n : ℕ) (w z : ℂ) := log ‖critical n (param z)-w‖

public lemma on_circle (p : 0 < r) (q : r < 1) (n : ℕ) (w : ℂ) :
    (fun z ↦ log ‖many (roots n w) z‖ - degree n * log r) =ᶠ[
      codiscreteWithin (sphere (0:ℂ) |r|)] single n w := by
  filter_upwards [self_mem_codiscreteWithin (sphere (0:ℂ) |r|),
    avoid p q (many_analytic (roots n w)) (many_at _)] with z h e
  have y := mem_sphere_zero_iff_norm.mp h
  rw [abs_of_pos p] at y
  have v : z ≠ 0 := norm_pos_iff.mp (p.trans_eq y.symm)
  rw [many_value v,count,factorization] at e
  have t := right_ne_zero_of_mul e
  rw [many_value v,count,factorization,norm_mul,norm_pow,y,Real.log_mul
    (pow_ne_zero _ p.ne') (norm_ne_zero_iff.mpr t),Real.log_pow,degree,single]
  ring

public lemma single_integrable (p : 0 < r) (q : r < 1) (n : ℕ) (w : ℂ) :
    CircleIntegrable (single n w) 0 r := by
  have a := ((many_analytic (roots n w)).mono
    (sphere_subset_closedBall.trans (incl p q))).meromorphicOn.circleIntegrable_log_norm
  exact CircleIntegrable.congr_codiscreteWithin (on_circle p q n w)
    (a.sub (circleIntegrable_const _ 0 r))

public theorem single_bound (p : 0 < r) (q : r < 1) (u : ‖w‖ ≤ target k) (n : ℕ) :
    circleAverage (single n w) 0 r ≤ loss k - degree n*log r := by
  have a := ((many_analytic (roots n w)).mono
    (sphere_subset_closedBall.trans (incl p q))).meromorphicOn.circleIntegrable_log_norm
  rw [← Real.circleAverage_congr_codiscreteWithin (on_circle p q n w) p.ne',
    Real.circleAverage_fun_sub a (circleIntegrable_const ..),Real.circleAverage_const]
  exact sub_le_sub ((many_bound p q _).trans (green_sum u n)) le_rfl
end Return
end
end MandelbrotArea.Faber
