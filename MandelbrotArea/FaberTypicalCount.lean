module

public import MandelbrotArea.FaberNoiseCorrelation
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
# Counting close pairs in a finite sum of logarithmic products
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

@[expose] public def close (k i j : ℕ) : Prop := j < i+10*k ∧ i < j+10*k

public instance close_decidable (k i j : ℕ) : Decidable (close k i j) := by
  unfold close
  infer_instance

public lemma count (k i n : ℕ) :
    ((range n).filter (close k i)).card ≤ 20*k := by
  have a : (range n).filter (close k i) ⊆ Finset.Ico (i-10*k) (i+10*k) := by
    intro j e
    have h := (Finset.mem_filter.mp e).2
    unfold close at h
    exact Finset.mem_Ico.mpr ⟨by omega,h.1⟩
  exact (Finset.card_le_card a).trans (by rw [Nat.card_Ico];omega)

@[expose] public def diagonal (k : ℕ) := 2*π*(Noise.span k)^2
@[expose] public def far (k : ℕ) := 2*π*(18*Noise.span k*Return.loss k)

public lemma diagonal_nonneg (k : ℕ) : 0 ≤ diagonal k := by unfold diagonal;positivity
public lemma far_nonneg (k : ℕ) : 0 ≤ far k := by
  have p := span_pos k
  unfold far Return.loss
  positivity

public lemma entry (t : 3 ≤ k) (i j : ℕ) :
    (∫ θ in angles, jointCost k i j θ) ≤ far k + (if close k i j then diagonal k else 0) := by
  by_cases e : close k i j
  · rw [ite_eq_left e]
    exact (universal k i j).trans (le_add_of_nonneg_left (far_nonneg _))
  rw [ite_eq_right e,add_zero]
  by_cases h : i + 10*k ≤ j
  · exact correlation t h
  have u : j+10*k ≤ i := by unfold close at e;omega
  have a : jointCost k i j = jointCost k j i := funext fun _ ↦ mul_comm _ _
  rw [a]
  exact correlation t u

public lemma row (t : 3 ≤ k) (n i : ℕ) :
    (∑ j ∈ range n, ∫ θ in angles, jointCost k i j θ) ≤
      n * far k + (20*k:ℝ)*diagonal k := by
  refine (Finset.sum_le_sum (s:=range n) (fun j _ ↦ entry t i j)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,Finset.sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast count k i n)
    (diagonal_nonneg _))
end Typical
end
end MandelbrotArea.Faber
