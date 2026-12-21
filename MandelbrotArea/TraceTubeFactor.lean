module

public import MandelbrotArea.TraceTubeMajor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The gain from a vacant annulus pays for the terminal derivative
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

public theorem decay (l : depth h ≤ n) :
    loss h 256 ^ 2 * (2:ℝ)^(n-depth h) ≤
      budget (depth h)^2 * 2^n * (scale h)^2 := by
  have P := scale_pos h
  have W : (2:ℝ)^(n-depth h) = 2^n * (scale h)^1024 := by
    rw [scale,inv_pow,← pow_mul,Nat.mul_comm h 1024,← div_eq_mul_inv,
      eq_div_iff (by positivity),← pow_add,← depth,Nat.sub_add_cancel l]
  rw [loss,div_pow,← pow_mul,W]
  have e : (scale h)^1024 = (scale h)^512*(scale h)^512 := by
    rw [← pow_add]
  rw [e,← mul_assoc,← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one P.le (scale_le h) (by decide : 2 ≤ 512)) (by positivity)

public theorem saving (l : depth h ≤ n) (i : Slot h) :
    loss h (order h i)^2 * (2:ℝ)^(n-length h i) * cap h i^2 ≤
      9 * (budget (depth h)^2 * 2^n * (scale h)^2) := by
  cases i with
  | none =>
    change loss h 256 ^ 2 * (2:ℝ)^(n-depth h) * 3^2 ≤ _
    linarith only [decay l]
  | some i =>
    let t := scale h
    have p : 0 < t := scale_pos h
    let j := i.2.val
    change (budget (depth h)/t^j)^2 * (2:ℝ)^(n-i.1.val) * (t^(j+1))^2 ≤ _
    rw [mul_right_comm,pow_succ t j,← mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    have X := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le n i.1.val)
    have v := mul_le_mul_of_nonneg_left X (sq_nonneg (budget (depth h)*scale h))
    unfold t
    linarith only [v,show 0 ≤ budget (depth h)^2 * 2^n * scale h^2 by positivity]

public lemma earlier_cost (l : depth h ≤ n) :
    2*total h^2 * (2*(2:ℝ)^(n-depth h))*3^2 ≤
      36*(depth h:ℝ)^2*(budget (depth h)^2 * 2^n * scale h^2) := by
  unfold total
  linarith only [mul_le_mul_of_nonneg_left (decay l) (sq_nonneg (depth h:ℝ))]
end Tube

end
end MandelbrotArea.Periods.Backward
