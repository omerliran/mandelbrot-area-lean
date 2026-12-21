module

public import MandelbrotArea.TraceCompareLocal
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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The degree absorbs the cost at full depth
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
namespace Compare
open Weak Green Directional Fiber
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

public lemma length_scale (h : ℕ) : (depth h:ℝ)+1 ≤ 2^(10+h) := by
  have q : (h:ℝ)+1 ≤ 2^h := by
    exact_mod_cast (show h+1 ≤ 2^h from Nat.lt_two_pow_self)
  rw [pow_add,depth]
  push_cast
  linarith only [q]

public lemma overhead (u : 0 < h) :
    11664*((depth h:ℝ)+1)^4 * (scale h)^254 ≤ 1 := by
  rw [scale,inv_pow,← div_eq_mul_inv,div_le_one (by positivity),← pow_mul]
  refine le_trans (mul_le_mul (show (11664:ℝ) ≤ 2^14 by norm_num)
    (pow_le_pow_left₀ (by positivity) (length_scale h) 4) (by positivity) (by positivity)) ?_
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

public lemma final_price (h : ℕ) :
    16*price h^2 * 3^2 * (scale h)^1024 =
      11664*((depth h:ℝ)+1)^4 * (scale h)^254 * (budget (depth h)^2 * (scale h)^2) := by
  have t := scale_pos h
  rw [price,Fiber.cost,loss]
  field_simp
  ring

public theorem unit_cost (u : 0 < h) (i : Slot h) :
    label h i * (cap h i)^2 ≤
      2^(length h i) * (budget (depth h)^2 * (scale h)^2) := by
  have t := scale_pos h
  cases i with
  | none =>
    rw [label,ite_eq_left rfl,cap,length,← div_le_iff₀' (by positivity)]
    have W : ((2:ℝ)^(depth h))⁻¹ = (scale h)^1024 := by
      rw [scale,inv_pow,← pow_mul,depth,Nat.mul_comm]
    rw [div_eq_mul_inv,W,final_price]
    exact mul_le_of_le_one_left (by positivity) (overhead u)
  | some i =>
    rw [label,ite_eq_right (by simp),cap,order,loss]
    rw [pow_succ (scale h),mul_assoc,← mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity),mul_pow]

public theorem unit_scale (u : 0 < h) (l : depth h ≤ n) (i : Slot h) :
    ((2:ℝ)^n)⁻¹ * (label h i * (2^(n-length h i) * cap h i^2)) ≤
      budget (depth h)^2 * (scale h)^2 := by
  rw [inv_mul_le_iff₀ (by positivity)]
  have T := mul_le_mul_of_nonneg_left (unit_cost u i)
    (by positivity : 0 ≤ (2:ℝ)^(n-length h i))
  rw [← mul_assoc _ (_^(length h i)),← pow_add,Nat.sub_add_cancel ((shorter h i).trans l)] at T
  rwa [mul_left_comm (label h i)]
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
