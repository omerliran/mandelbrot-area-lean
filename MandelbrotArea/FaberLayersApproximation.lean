module

public import MandelbrotArea.FaberLayersCut
public import MandelbrotArea.FaberLayersCascade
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
# Doubling the precision and recovering any coefficient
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

public lemma double (p : 0 < L)
    (e : X^(L*shift (n+1)) ∣ cascadeSeries (n+1) - part (n+1) L) :
    X^(2*L*shift n) ∣ cascadeSeries n - part n (2*L) := by
  have b : 2*L*shift n ≤ L*shift (n+1) := by
    rw [shift_next,Nat.mul_add,Nat.mul_assoc 2 L,Nat.mul_left_comm 2 L]
    exact Nat.le_add_right _ _
  have y := (pow_dvd_pow X b).trans e
  rw [series_step,← paired n p,add_sub_add_right_eq_sub] at y
  apply (series_unit n (by positivity : 0 < 2*L)).dvd_mul_left.mp
  rw [← sq_sub_sq]
  simpa only [sub_sub_sub_cancel_right] using dvd_sub y (omitted n (2*L))

public theorem dyadic_precision (n k : ℕ) :
    X^(2^k*shift n) ∣ cascadeSeries n - part n (2^k) := by
  induction k generalizing n with
  | zero => simpa only [pow_zero] using base n
  | succ k ih =>
    rw [pow_succ']
    exact double (by positivity) (ih _)

public lemma tail_piece {l : ℕ} (b : L ≤ l) (h : j < L*shift n) :
    cf j (piece n l) = 0 := by
  rw [piece,coeff_mul_X_pow',
    ite_eq_right (h.trans_le (Nat.mul_le_mul_right _ b)).not_ge]

public theorem recover (h : j < L*shift n) :
    a n j = ∑ i ∈ range L, cf j (piece n i) := by
  have e := Nat.lt_two_pow_self (n:=L)
  have d := X_pow_dvd_iff.mp (dyadic_precision n L) j
    (h.trans_le (Nat.mul_le_mul_right _ e.le))
  rw [map_sub,series_coeff,sub_eq_zero,part,map_sum] at d
  rw [d]
  exact (Finset.sum_subset (Finset.range_mono e.le) fun i _ y ↦
    tail_piece (Nat.le_of_not_gt (mt Finset.mem_range.mpr y)) h).symm
end Layers
end
end MandelbrotArea.Faber
