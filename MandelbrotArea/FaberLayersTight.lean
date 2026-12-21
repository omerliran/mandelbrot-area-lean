module

public import MandelbrotArea.FaberLayersWindow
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
# A tail estimate uniform in the dyadic degree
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

public lemma block_nonneg (n m : ℕ) : 0 ≤ blockSize n m :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

public lemma place_floor (n m j : ℕ) : m*2^n ≤ place n m j := by
  have e := shift_eq n
  have b := Nat.one_le_two_pow (n:=n)
  have w := Nat.mul_le_mul_left m (show 2^n ≤ shift n by omega)
  unfold place
  omega

public lemma finite_weight (n : ℕ) (J : Finset ℕ) :
    ∑ m ∈ J, (m:ℝ)*blockSize n m ≤ 1 := by
  let S := J ×ˢ range (shift n)
  have h := distinct n S fun x a ↦ Finset.mem_range.mp (Finset.mem_product.mp a).2
  have w := row_bound n (S.image (fun x ↦ place n x.1 x.2))
  rw [Finset.sum_image h,Finset.sum_product] at w
  apply le_trans _ w
  apply Finset.sum_le_sum
  intro m _
  rw [blockSize,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [charge]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (le_div_iff₀ (degree_pos n)).mpr
  unfold degree
  exact_mod_cast place_floor n m j

public lemma tight_finite (n : ℕ) (J : Finset ℕ) (k : ℕ) (p : 0 < k) :
    ∑ m ∈ J, blockSize n (m+k) ≤ 1/(k:ℝ) := by
  apply (le_div_iff₀' (by positivity)).mpr
  have h := finite_weight n (J.image (fun i ↦ i+k))
  rw [Finset.sum_image (by intro a _ b _ g;exact Nat.add_right_cancel g)] at h
  rw [Finset.mul_sum]
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (by simp) (block_nonneg _ _)

public lemma block_summable (n : ℕ) : Summable (blockSize n) :=
  (summable_nat_add_iff 1).mp
    (summable_of_sum_le (fun _ ↦ block_nonneg _ _) (fun J ↦ tight_finite n J _ Nat.one_pos))

public theorem tight (n : ℕ) (p : 0 < k) :
    ∑' m, blockSize n (m+k) ≤ 1/(k:ℝ) :=
  ((summable_nat_add_iff k).mpr (block_summable n)).tsum_le_of_sum_le
    (fun J ↦ tight_finite n J _ p)
end Layers
end
end MandelbrotArea.Faber
