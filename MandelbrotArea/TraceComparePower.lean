module

public import MandelbrotArea.TraceCompareBalance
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

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Absorbing every polynomial loss below the critical exponent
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

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

public lemma geometric (A : ℝ) (k : ℕ) :
    ∀ᶠ h : ℕ in atTop, A * ((h:ℝ)^k * scale h) ≤ 1 := by
  have T := (summable_pow_mul_geometric_of_norm_lt_one k
    (by norm_num : ‖(1/2:ℝ)‖ < 1)).tendsto_atTop_zero.const_mul A
  rw [mul_zero] at T
  simpa only [scale,one_div,inv_pow] using T.eventually (ge_mem_nhds zero_lt_one)

@[expose] public def constant : ℝ :=
  131073 * (36*1024^2+18) * (512*1025^4)^2

public lemma poly (p : 0 < h) : envelope h ≤ constant * (h:ℝ)^11 * scale h^2 := by
  have A : 2^h * envelope h ≤ constant * ((h:ℝ)^11 * scale h) := by
    simpa only [constant,scale,one_div,inv_pow] using polynomial_bound h p
  have E := mul_le_mul_of_nonneg_right A (scale_pos h).le
  rw [mul_right_comm _ (envelope h),show 2^h * scale h = 1 from
    mul_inv_cancel₀ (by positivity),one_mul] at E
  exact E.trans_eq (by ring)

public lemma absorbed (p q : ℕ) (e : 257*q < p) :
    ∀ᶠ h : ℕ in atTop, ((1+squarePi) * envelope h)^p ≤ ((scale h)^514)^q := by
  let D := (1+squarePi)*constant
  filter_upwards [geometric (D^p) (11*p),eventually_gt_atTop 0] with h E y
  have u : 0 ≤ 1+squarePi := by linarith only [squarePi_nonneg]
  have t := scale_pos h
  have b : 0 ≤ D := mul_nonneg u (by unfold constant; positivity)
  refine le_trans (pow_le_pow_left₀ (mul_nonneg u (envelope_pos _).le)
    (mul_le_mul_of_nonneg_left (poly y) u) p) ?_
  rw [← mul_assoc,← mul_assoc]
  change (D * (h:ℝ)^11 * scale h^2)^p ≤ _
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
  have G := pow_le_pow_of_le_one t.le (scale_le h) (show 514*q+1 ≤ 2*p by omega)
  refine le_trans (mul_le_mul_of_nonneg_left G (by positivity)) ?_
  rw [pow_succ,mul_comm ((scale h)^(514*q)),← mul_assoc,mul_assoc (D^p)]
  exact mul_le_of_le_one_left (by positivity) E
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
