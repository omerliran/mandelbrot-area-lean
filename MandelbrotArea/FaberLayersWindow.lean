module

public import MandelbrotArea.FaberLayersLeak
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
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The unweighted energy in each moving window has an exact limit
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
open Block
namespace Layers

open PowerSeries
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
variable {U V W G H : PS} {u₀ v₀ : ℕ → PS} {p q L t : ℕ}

variable {𝕜 𝕝 : Type} [CommRing 𝕜] [CommRing 𝕝]

@[expose] public def blockSize (n m : ℕ) :=
  ∑ j ∈ range (shift n), ‖MandelbrotArea.coeff (rest n) (place n m j)‖^2

@[expose] public def earlier (n m : ℕ) := ∑ j ∈ range (shift n), ‖leak n m j‖^2

public lemma sq_distance (a b : ℂ) :
    |‖a+b‖^2-‖b‖^2| ≤ ‖a‖^2+2*(‖a‖*‖b‖) := by
  have e := abs_norm_sub_norm_le (a+b) b
  rw [add_sub_cancel_right] at e
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖a+b‖ + ‖b‖)]
  apply le_trans (mul_le_mul (add_le_add_left (norm_add_le a b) ‖b‖) e
    (abs_nonneg _) (by positivity))
  exact le_of_eq (by ring)

public lemma block_error (n m : ℕ) :
    |blockSize n m - running m (shift n)| ≤ earlier n m +
      2*(Real.sqrt (earlier n m)*Real.sqrt (running m (shift n))) := by
  unfold blockSize running earlier
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sum_mul_le_sqrt_mul_sqrt (range (shift n)) (fun j ↦ ‖leak n m j‖)
    (fun j ↦ ‖value m j‖)) zero_le_two))
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j d
  rw [separate (Finset.mem_range.mp d)]
  exact sq_distance _ _

public theorem block_limit (m : ℕ) :
    Tendsto (fun n ↦ blockSize n m) atTop (𝓝 (size m)) := by
  have p := (running_limit m).comp shift_top
  have v : Tendsto (fun n ↦ earlier n m) atTop (𝓝 0) := leak_limit m
  have h := v.add ((v.sqrt.mul p.sqrt).const_mul 2)
  rw [Real.sqrt_zero,zero_mul,mul_zero,add_zero] at h
  have l := p.sub h
  have u := p.add h
  rw [sub_zero] at l
  rw [add_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le l u
  · intro n
    simp only [comp_apply]
    linarith only [(abs_le.mp (block_error n m)).1]
  intro n
  exact sub_le_iff_le_add'.mp (abs_le.mp (block_error n m)).2
end Layers
end
end MandelbrotArea.Faber
