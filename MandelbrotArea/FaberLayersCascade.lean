module

public import MandelbrotArea.FaberLayersTable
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
# Formal identities for the actual exterior map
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

public lemma series_coeff (n j : ℕ) : cf j (cascadeSeries n) = a n j := coeff_mk _ _

public lemma series_step (n : ℕ) :
    cascadeSeries (n+1) = (cascadeSeries n)^2 + cascadeSeries 0 * X^shift n := by
  apply PowerSeries.ext
  intro j
  rw [map_add,series_coeff,pow_two,PowerSeries.coeff_mul,coeff_mul_X_pow',
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [series_coeff]
  change a (n+1) j = conv (a n) j + _
  cases j with
  | zero =>
    simp [conv,a_constant,(shift_pos n).not_ge]
  | succ j =>
    rw [ends _ (a_constant n)]
    have e := a_recurrence n j
    linear_combination -2*e

public lemma series_unit (n : ℕ) (p : 0 < L) :
    IsUnit (cascadeSeries n + part n L) := by
  rw [isUnit_iff_constantCoeff,map_add,← coeff_zero_eq_constantCoeff_apply,
    series_coeff,a_constant,← coeff_zero_eq_constantCoeff_apply,part,map_sum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr p)]
  · rw [piece_zero,coeff_one]
    norm_num
  intro i _ d
  rw [piece,coeff_mul_X_pow',ite_eq_right (Nat.not_le.mpr
    (Nat.mul_pos (Nat.pos_of_ne_zero d) (shift_pos n)))]

public lemma base (n : ℕ) : X^(1*shift n) ∣ cascadeSeries n - part n 1 := by
  rw [one_mul,part,Finset.sum_range_one,piece_zero,X_pow_dvd_iff]
  intro j y
  rw [map_sub,series_coeff,coeff_one]
  by_cases q : j=0
  · simp [q,a_constant]
  rw [ite_eq_right q,gap (Nat.pos_of_ne_zero q) y,sub_zero]
end Layers
end
end MandelbrotArea.Faber
