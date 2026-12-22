module

public import MandelbrotArea.FaberRadicalLimits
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

public import Mathlib.RingTheory.PowerSeries.Derivative

public import Mathlib.Analysis.Real.Pi.Wallis

/-!
# Two telescoping rules for shifted central binomial weights
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Bernoulli
open Harmonic Exchange
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {a t y : ℂ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

open Hardy Lacunary
open Grunsky (plan canonical)
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
open PowerSeries
variable {U V W : PS}

public lemma telescope {g f h : ℕ → ℝ} {x y : ℝ} (a : ∀ k, 0 ≤ g k)
    (u : Tendsto f atTop (𝓝 x)) (b : HasSum h y)
    (v : ∀ k, g k = f (k+1)-f k + h k) : HasSum g (x-f 0+y) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg a _).mpr
  refine ((u.sub_const (f 0)).add b.tendsto_sum_nat).congr' ?_
  refine Eventually.of_forall fun n ↦ ?_
  simp_rw [v,Finset.sum_add_distrib,Finset.sum_range_sub]

@[expose] public def moment (j k : ℕ) :=
  (2*(j:ℝ)+1)^2*p j^2*p k^2/(4*(k+j+1))

@[expose] public def partialSquare (j : ℕ) := ∑ i ∈ range (j+1), p i^2

public lemma moment_zero (k : ℕ) : moment 0 k = flux 0 (k+1)-flux 0 k := by
  have h (i : ℕ) : flux 0 i = i*p i^2 := by
    by_cases e : i=0
    · simp [e,flux]
    rw [flux,Nat.cast_zero,add_zero,sq (i:ℝ),mul_div_cancel_right₀ _ (by exact_mod_cast e)]
  rw [moment,h,h,p_zero,p_succ,Nat.cast_succ,Nat.cast_zero]
  field_simp
  ring

public lemma moment_step (j k : ℕ) :
    moment (j+1) k = p (j+1)^2 * flux (j+1) (k+1) -
      p (j+1)^2 * flux (j+1) k + moment j k := by
  unfold flux moment
  rw [p_succ j,p_succ k]
  push_cast
  rw [show (k:ℝ)+1+(j+1) = k+(j+1)+1 by ring,← add_assoc (k:ℝ) j 1]
  field_simp
  ring
end Bernoulli
end
end MandelbrotArea.Faber
