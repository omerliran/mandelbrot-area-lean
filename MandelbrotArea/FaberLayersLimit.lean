module

public import MandelbrotArea.FaberLayersCharge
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
# Using the area theorem to control all earlier layers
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

@[expose] public def IsLimit (m : ℕ) :=
  ∀ j, Tendsto (fun n ↦ MandelbrotArea.coeff (rest n) (place n m j))
    atTop (𝓝 (value m j))

public lemma value_limit (H : ∀ i < m, Tendsto (value i) atTop (𝓝 0)) :
    IsLimit m := by
  intro j
  have e : Tendsto (fun n ↦ ∑ i ∈ range m, value i ((m-i)*shift n+j)) atTop
      (𝓝 (∑ _i ∈ range m, (0:ℂ))) := by
    apply tendsto_finsetSum
    intro i b
    have u := Finset.mem_range.mp b
    apply (H i u).comp
    apply tendsto_atTop_mono _ shift_top
    intro n
    exact (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt u)).trans (Nat.le_add_right ..)
  have y := e.add_const (value m j)
  rw [Finset.sum_const_zero,zero_add] at y
  refine y.congr' ?_
  filter_upwards [shift_top.eventually (eventually_gt_atTop j)] with n l
  exact (separate l m).symm

public lemma charge_limit (h : IsLimit m) (j : ℕ) :
    Tendsto (fun n ↦ charge n (place n m j)) atTop (𝓝 (moment m j)) :=
  (frequency m j).mul ((h j).norm.pow 2)

public lemma finite_bound (S : Finset (ℕ × ℕ)) (h : ∀ x ∈ S, IsLimit x.1) :
    ∑ x ∈ S, moment x.1 x.2 ≤ 1 :=
  le_of_tendsto (tendsto_finsetSum S (fun x e ↦ charge_limit (h x e) x.2)) (limit_bound S)

public lemma row_finite (h : IsLimit m) (J : Finset ℕ) : ∑ j ∈ J, moment m j ≤ 1 := by
  have e := finite_bound ({m} ×ˢ J) (by
    intro x l
    rw [Finset.mem_singleton.mp (Finset.mem_product.mp l).1]
    exact h)
  rwa [Finset.sum_product,Finset.sum_singleton] at e

public lemma row_decay (h : IsLimit m) : Tendsto (value m) atTop (𝓝 0) := by
  have e : Summable (moment m) :=
    summable_of_sum_le (fun _ ↦ by unfold moment;positivity) (row_finite h)
  have K : Summable (fun j ↦ ‖value m j‖^2) :=
    .of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun _ ↦ le_mul_of_one_le_left (sq_nonneg _) (by simp)) e
  have t := K.tendsto_atTop_zero.sqrt
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using t
end Layers
end
end MandelbrotArea.Faber
