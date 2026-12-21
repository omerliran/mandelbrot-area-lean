module

public import MandelbrotArea.FaberLayersTight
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
# Passing the unweighted mass through both infinite sums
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

@[expose] public def volumeSum := ∑' m, size m

public lemma size_summable : Summable size := summable_values.prod

public lemma piece_limit (k : ℕ) :
    Tendsto (fun n ↦ ∑ m ∈ range k, blockSize n m)
      atTop (𝓝 (∑ m ∈ range k, size m)) :=
  tendsto_finsetSum (range k) fun m _ ↦ block_limit m

public theorem mass_limit :
    Tendsto (fun n ↦ ∑' m, blockSize n m) atTop (𝓝 volumeSum) := by
  have h : Tendsto (fun k ↦ ∑ m ∈ range k, size m) atTop (𝓝 volumeSum) :=
    size_summable.hasSum.tendsto_sum_nat
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a l
    obtain ⟨k,y⟩ := (h.eventually (lt_mem_nhds l)).exists
    filter_upwards [(piece_limit k).eventually (lt_mem_nhds y)] with n v
    exact lt_of_lt_of_le v ((block_summable n).sum_le_tsum _ fun _ _ ↦ block_nonneg n _)
  intro a l
  have T := h.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [add_zero] at T
  obtain ⟨k,y,t⟩ := ((T.eventually (gt_mem_nhds l)).and (eventually_gt_atTop 0)).exists
  filter_upwards [((piece_limit k).add_const (1/(k:ℝ))).eventually
    (gt_mem_nhds y)] with n v
  rw [← (block_summable n).sum_add_tsum_nat_add k]
  exact lt_of_le_of_lt (add_le_add le_rfl (tight n t)) v
end Layers
end
end MandelbrotArea.Faber
