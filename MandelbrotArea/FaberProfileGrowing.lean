module

public import MandelbrotArea.FaberProfileControl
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
/-!
# Vanishing total error when the side is at most the square root of the spacing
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
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
namespace Profile
open Periods.RadialSum.TracePair.Rotation
open Real (circleAverage)

variable {B F W : ℂ → ℂ} {L p q : ℕ} {Y : ℕ → ℝ}

open Periods.Susceptibility (atOrigin origin_one origin_mul origin_scale)

variable {K : ℕ} {ξ ζ : ℕ × ℕ} {U V : ℕ × ℕ → ℝ}

variable {N : ℕ → ℕ}

@[expose] public def side (n : ℕ) := Nat.sqrt (shift n)

public lemma side_top : Tendsto side atTop atTop :=
  Filter.tendsto_atTop.mpr fun k ↦ (shift_top.eventually (eventually_ge_atTop (k*k))).mono
    fun _ t ↦ Nat.le_sqrt.mpr t

public lemma side_bound (n : ℕ) : side n * side n ≤ shift n :=
  Nat.sqrt_le _

public theorem error_limit (u : Tendsto N atTop atTop)
    (b : ∀ᶠ n in atTop, N n * N n ≤ shift n) :
    Tendsto (fun n ↦ ∑ x ∈ box (N n), error n x) atTop (𝓝 0) := by
  have t : Tendsto (fun n ↦ ∑ x ∈ box (N n), target x) atTop (𝓝 (∑' x, target x)) :=
    (show Tendsto (fun s : Finset (ℕ × ℕ) ↦ ∑ x ∈ s, target x) atTop _
      from target_summable.hasSum).comp (box_top.comp u)
  have y := (t.const_sub (∑' x, target x)).const_mul 2
  rw [sub_self,mul_zero] at y
  have q : Tendsto (fun n ↦ ∑ x ∈ box (N n), prior n x) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds y
      (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun _ _ ↦ prior_nonneg n _)
      (b.mono fun _ g ↦ prior_total g)
  have w := q.add ((q.sqrt.mul t.sqrt).const_mul 2)
  rw [Real.sqrt_zero,zero_mul,mul_zero,add_zero] at w
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w
    (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun _ _ ↦ error_nonneg n _)
    (b.mono fun _ g ↦ error_total (small_bound g))
end Profile
end
end MandelbrotArea.Faber
