module

public import MandelbrotArea.FaberLayersMass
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
# Convergence of the mean square of the regular Laurent parts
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

@[expose] public def raw (n j : ℕ) := ‖MandelbrotArea.coeff (rest n) j‖^2
@[expose] public def rowSize (n : ℕ) := ∑' j, raw n j

public lemma raw_sum (n : ℕ) : Summable (raw n) := by
  rw [← summable_nat_add_iff 1]
  apply Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    _ (((summable_nat_add_iff 1).mpr (row_sum n).summable).div_const π)
  intro j
  dsimp only [raw,rowCost]
  rw [mul_assoc,mul_div_cancel_left₀ _ Real.pi_pos.ne']
  exact le_mul_of_one_le_left (sq_nonneg _) (by simp)

public lemma group (n k : ℕ) :
    ∑ j ∈ range (2^n-1+k*shift n), raw n j = ∑ m ∈ range k, blockSize n m := by
  induction k with
  | zero =>
    rw [Nat.zero_mul,add_zero,Finset.sum_range_zero]
    apply Finset.sum_eq_zero
    intro j y
    simp [raw,before (Finset.mem_range.mp y)]
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,Finset.sum_range_add,ih,Finset.sum_range_succ]
    rfl

public lemma rowSize_eq (n : ℕ) : rowSize n = ∑' m, blockSize n m := by
  have h : Tendsto (fun k ↦ 2^n-1 + k*shift n) atTop atTop :=
    tendsto_atTop_mono
      (fun k ↦ (Nat.le_mul_of_pos_right k (shift_pos n)).trans (Nat.le_add_left ..))
      tendsto_id
  exact tendsto_nhds_unique ((raw_sum n).hasSum.tendsto_sum_nat.comp h)
    ((block_summable n).hasSum.tendsto_sum_nat.congr' (Eventually.of_forall fun k ↦
      (group n k).symm))

public theorem rows : Tendsto rowSize atTop (𝓝 (∑' m, ∑' j, ‖value m j‖^2)) :=
  mass_limit.congr' (Eventually.of_forall fun n ↦ (rowSize_eq n).symm)
end Layers
end
end MandelbrotArea.Faber
