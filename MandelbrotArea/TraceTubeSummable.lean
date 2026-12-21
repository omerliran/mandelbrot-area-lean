module

public import MandelbrotArea.TraceTubeVertical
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
# Exponential summability of the normalized mass bounds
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

public theorem polynomial_bound (h : ℕ) (u : 0 < h) :
    (2:ℝ)^h * envelope h ≤
      (131073 * (36*1024^2+18) * (512*1025^4)^2) * ((h:ℝ)^11 * (1/2:ℝ)^h) := by
  have q : (1:ℝ) ≤ h := Nat.one_le_cast.mpr u
  have p : 0 ≤ (h:ℝ) := by positivity
  have b : ((depth h:ℝ)*128+1) ≤ 131073*(h:ℝ) := by
    unfold depth
    push_cast
    linarith only [q]
  have w : 36*(depth h:ℝ)^2+18 ≤ (36*1024^2+18)*(h:ℝ)^2 := by
    unfold depth
    push_cast
    linarith only [one_le_pow₀ (n:=2) q]
  have f : budget (depth h) ≤ 512*(1025*(h:ℝ))^4 := by
    unfold budget depth
    push_cast
    gcongr
    linarith only [q]
  have E : (2:ℝ)^h * scale h^2 = (1/2:ℝ)^h := by
    rw [scale,sq,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,one_div,inv_pow]
  have H := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul b w (by positivity) (by positivity)) (pow_le_pow_left₀
      (budget_pos _).le f 2) (sq_nonneg _) (by positivity)) (sq_nonneg (scale h))
  apply (mul_le_mul_of_nonneg_left H (by positivity : (0:ℝ) ≤ 2^h)).trans
  rw [← E]
  exact le_of_eq (by ring)

/-- Exponential summability, sufficient to pass logarithmic
singularities through a limiting trace estimate. -/
public theorem summable : Summable (fun h ↦ (2:ℝ)^h * envelope h) := by
  have b := (summable_pow_mul_geometric_of_norm_lt_one 11
    (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left
      (131073 * (36*1024^2+18) * (512*1025^4)^2)
  rw [← summable_nat_add_iff 1] at b ⊢
  exact Summable.of_nonneg_of_le (fun h ↦
    mul_nonneg (by positivity) (envelope_pos (h+1)).le)
      (fun h ↦ polynomial_bound (h+1) (Nat.succ_pos h)) b
end Tube

end
end MandelbrotArea.Periods.Backward
