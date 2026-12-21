module

public import MandelbrotArea.FaberOrbit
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

/-!
# Sharp forced initial gap in every dyadic row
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
namespace Block
public lemma shift_eq (n : ℕ) : shift n + 1 = 2*2^n := by
  unfold shift
  rw [pow_succ',Nat.sub_add_cancel (by exact Nat.succ_le_of_lt (by positivity))]

public lemma shift_next (n : ℕ) : shift (n+1) = 2 * shift n + 1 := by
  have a₀ := shift_eq n
  have h := shift_eq (n+1)
  rw [pow_succ'] at h
  omega

public lemma vanish_pos (p : 0 < j) (h : j < 2^n) : a n j = 0 := by
  cases j with
  | zero => omega
  | succ => exact a_vanish h

public lemma square_silent (h : j+1 < 2*2^n) :
    (∑ i ∈ range j, a n (i+1) * a n (j-i)) = 0 := by
  apply Finset.sum_eq_zero
  intro i e
  have p := Finset.mem_range.mp e
  by_cases q : i+1 < 2^n
  · rw [a_vanish q,zero_mul]
  rw [vanish_pos (by omega) (show j-i < 2^n by omega),mul_zero]

/-- Almost twice the degree is forced to vanish. -/
public theorem gap (p : 0 < j) (h : j < shift n) : a n j = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    have t := shift_eq n
    rw [a_recurrence,a_vanish (by rw [pow_succ'];omega),square_silent (by omega),
      ite_eq_right (by omega)]
    norm_num
end Block
end
end MandelbrotArea.Faber
