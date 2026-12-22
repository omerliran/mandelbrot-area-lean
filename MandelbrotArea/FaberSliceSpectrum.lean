module

public import MandelbrotArea.FaberSliceFilter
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
# A closed filtered sum over the two indices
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
namespace Slice
open Harmonic Exchange
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {t y : ℂ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

open Hardy Lacunary
open Grunsky (plan canonical)
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
open PowerSeries
variable {U V W : PS}
open Bernoulli (p)

public theorem spectrum (s : Finset ℕ) (p : ℕ → ℂ) :
    HasSum (fun w : ℕ × ℕ ↦ π/2*((2*(w.2:ℝ)+1)*‖transform s p w.1 w.2‖^2))
      (quadratic s p covariance) := by
  let a (w : ℕ × ℕ) := π/2*((2*(w.2:ℝ)+1)*‖transform s p w.1 w.2‖^2)
  have x (i : ℕ) : ∑' k, a (i,k) = portion s p i := (portion_sum s p i).tsum_eq
  have u : Summable a := by
    refine (summable_prod_of_nonneg (fun w ↦ ?_)).mpr
      ⟨fun i ↦ (portion_sum s p i).summable,?_⟩
    · change 0 ≤ π/2*((2*(w.2:ℝ)+1)*‖transform s p w.1 w.2‖^2)
      positivity
    simp_rw [x]
    exact (portion_total s p).summable
  refine u.hasSum_iff.mpr ?_
  rw [u.tsum_prod]
  simp_rw [x]
  exact (portion_total s p).tsum_eq

public lemma entry_zero (i n : ℕ) :
    stream i n 0 = -(2:ℂ)⁻¹ * (if i ≤ n then bcoeff 2 (n-i) else 0) := by
  rw [stream]
  split
  · rw [← coordinate,exterior]
  rw [mul_zero]

@[expose] public def output (s : Finset ℕ) (p : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ s, p i * (if i ≤ n then bcoeff 2 (n-i) else 0)

public theorem leading_output (s : Finset ℕ) (p : ℕ → ℂ) (n : ℕ) :
    π/2*((2*(0:ℕ)+1:ℝ)*‖transform s p n 0‖^2) = π/8 * ‖output s p n‖^2 := by
  have v : transform s p n 0 = -(2:ℂ)⁻¹ * output s p n := by
    rw [transform,output,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [entry_zero,mul_left_comm]
  rw [v,norm_mul,norm_neg,norm_inv]
  norm_num
  ring
end Slice
end
end MandelbrotArea.Faber
