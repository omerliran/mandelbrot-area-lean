module

public import MandelbrotArea.FaberLayersSquare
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
# The layers and the terms contributed to each cascade row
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

@[expose] public def cascadeSeries (n : ℕ) : PS := PowerSeries.mk (a n)
@[expose] public def half : PS := C ((2:ℂ)⁻¹)
@[expose] public def layer := level half (cascadeSeries 0) X
@[expose] public def piece (n i : ℕ) := layer i * X^(i*shift n)
@[expose] public def part (n L : ℕ) := ∑ i ∈ range L, piece n i

public lemma half_ok : 2*half = 1 := by
  unfold half
  rw [← map_ofNat C 2,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]

public lemma layer_zero : layer 0 = 1 := level.eq_1 ..
public lemma piece_zero (n : ℕ) : piece n 0 = 1 := by simp [piece,layer_zero]

public lemma scale_terms (n m : ℕ) :
    conv (piece n) m = conv layer m * X^(m*shift n) := by
  unfold conv
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i e
  have t := Nat.le_of_lt_succ (Finset.mem_range.mp e)
  rw [piece,piece,mul_mul_mul_comm,← pow_add,← Nat.add_mul,Nat.add_sub_of_le t]

public theorem square_terms (n m : ℕ) :
    conv (piece n) m + (if m=1 then cascadeSeries 0 * X^shift n else 0) =
      if 2 ∣ m then piece (n+1) (m/2) else 0 := by
  have y : (if m=1 then cascadeSeries 0 * X^shift n else 0) =
      (if m=1 then cascadeSeries 0 else 0)*X^(m*shift n) := by
    split
    · next e => rw [e,one_mul]
    rw [zero_mul]
  rw [scale_terms,y,← add_mul,layer,square _ _ _ half_ok]
  split
  · next h =>
    rw [piece,layer,mul_comm (X^_),mul_assoc,← pow_add,shift_next]
    congr 2
    have e := Nat.div_mul_cancel h
    rw [Nat.mul_add,← Nat.mul_assoc,e,mul_one,add_comm (m*shift n)]
  rw [zero_mul]
end Layers
end
end MandelbrotArea.Faber
