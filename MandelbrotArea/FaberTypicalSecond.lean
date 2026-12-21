module

public import MandelbrotArea.FaberTypicalCount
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

/-!
# A finite second moment bound and the expected size of the discarded logarithm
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

@[expose] public def truncated (k n : ℕ) (θ : ℝ) :=
  (∑ i ∈ range n, clippedDepth i k θ)/(n:ℝ)
@[expose] public def square (k n : ℕ) (θ : ℝ) := (truncated k n θ)^2
@[expose] public def uncut (n : ℕ) (θ : ℝ) := ∑ i ∈ range n, depth i θ
@[expose] public def excess (k n : ℕ) (θ : ℝ) :=
  (∑ i ∈ range n, bill k i θ)/(n:ℝ)

public lemma expansion (k n : ℕ) :
    square k n = fun θ ↦
      (∑ i ∈ range n, ∑ j ∈ range n, jointCost k i j θ) / (n:ℝ)^2 := by
  funext θ
  rw [square,truncated,div_pow,pow_two (∑ i ∈ range n, clippedDepth i k θ),
    Finset.sum_mul_sum]
  rfl

public lemma square_integrable (k n : ℕ) : IntegrableOn (square k n) angles := by
  rw [expansion]
  exact (integrable_finsetSum (range n) (fun i _ ↦ integrable_finsetSum (range n)
    (fun j _ ↦ Noise.joint_integrable k i j))).div_const _

public lemma square_integral (k n : ℕ) :
    (∫ θ in angles, square k n θ) =
      (∑ i ∈ range n, ∑ j ∈ range n, ∫ θ in angles, jointCost k i j θ) / (n:ℝ)^2 := by
  rw [expansion,integral_div,integral_finsetSum (range n)
    (fun i _ ↦ integrable_finsetSum (range n) (fun j _ ↦ Noise.joint_integrable k i j))]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ (fun j _ ↦
    Noise.joint_integrable k i j)

public theorem second_moment (t : 3 ≤ k) (a : 0 < n) :
    (∫ θ in angles, square k n θ) ≤ far k + (20*k:ℝ)*diagonal k/n := by
  have p : 0 < (n:ℝ) := by exact_mod_cast a
  rw [square_integral]
  have g := Finset.sum_le_sum (s:=range n) (fun i _ ↦ row t n i)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at g
  refine (div_le_div_of_nonneg_right g (sq_nonneg _)).trans_eq ?_
  field_simp

public lemma excess_integrable (k n : ℕ) :
    IntegrableOn (excess k n) angles :=
  (integrable_finsetSum (range n) (fun i _ ↦ bill_integrable k i)).div_const _

public lemma excess_bound (k : ℕ) (a : 0 < n) :
    (∫ θ in angles, excess k n θ) ≤ 2*π*Return.loss k := by
  unfold excess
  rw [integral_div,integral_finsetSum (range n) (fun i _ ↦ bill_integrable k i)]
  have g := Finset.sum_le_sum (s:=range n) (fun i _ ↦ bill_mean k i)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at g
  rw [div_le_iff₀ (by positivity),mul_comm (2*π*Return.loss k)]
  exact g

public lemma excess_eq (k n : ℕ) (θ : ℝ) :
    truncated k n θ - excess k n θ = uncut n θ / n := by
  simp only [truncated,excess,bill,uncut,← sub_div,Finset.sum_sub_distrib,sub_sub_cancel]
end Typical
end
end MandelbrotArea.Faber
