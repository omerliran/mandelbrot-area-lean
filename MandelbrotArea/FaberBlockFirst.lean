module

public import MandelbrotArea.FaberBlockVanish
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
# An exact copy of the exterior coefficients in every dyadic row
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
public lemma square_gap (h : j+1 < 2*shift n) :
    (∑ i ∈ range j, a n (i+1) * a n (j-i)) = 0 := by
  apply Finset.sum_eq_zero
  intro i e
  have p := Finset.mem_range.mp e
  by_cases q : i+1 < shift n
  · rw [gap (by omega) q,zero_mul]
  rw [gap (by omega) (show j-i < shift n by omega),mul_zero]

public lemma first (p : shift n ≤ j) (q : j < 2*shift n) :
    a n j = -a 0 (j-shift n)/2 := by
  cases j with
  | zero => have := shift_pos n;omega
  | succ j =>
    rw [a_recurrence,gap (by omega) (by rw [shift_next];omega),
      square_gap q,ite_eq_left p,sub_zero,zero_sub]

public lemma before (h : j < 2^n-1) : coeff (rest n) j = 0 := by
  have k := shift_eq n
  rw [rest_coeff,gap (by omega) (by omega)]

public theorem block (h : j < shift n) :
    coeff (rest n) (2^n-1+j) = -a 0 j/2 := by
  have k := shift_eq n
  rw [rest_coeff,first (by omega) (by omega),show 2^n+(2^n-1+j)-shift n=j by omega]

public lemma leading (n : ℕ) : coeff (rest n) (2^n-1) = -1/2 := by
  simpa only [add_zero,a_constant] using block (shift_pos n)

public lemma shifted (h : j+1 < shift n) :
    coeff (rest n) (2^n+j) = -bcoeff 2 j/2 := by
  have p : 0 < 2^n := by positivity
  rw [show 2^n+j=2^n-1+(j+1) by omega,block h,a_exterior]
end Block
end
end MandelbrotArea.Faber
