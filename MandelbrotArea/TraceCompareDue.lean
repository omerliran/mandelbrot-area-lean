module

public import MandelbrotArea.TraceComparePrice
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
# Summing the terminal integrals over all labels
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

public lemma due_integral (u : 0 < h) (l : depth h ≤ n) (i : Slot h) :
    (∫⁻ c, due n h i c) ≤
      ENNReal.ofReal (budget (depth h)^2 * (scale h)^2) * NNReal.pi^2 := by
  unfold due
  rw [lintegral_const_mul' _ _ (by finiteness),
    lintegral_const_mul' _ _ (show ENNReal.ofReal (label h i) ≠ ∞ from
      ENNReal.ofReal_ne_top)]
  refine le_trans (mul_le_mul_right (mul_le_mul_right (whole _ _) _) _) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (unit_scale u l i)) ((NNReal.pi:ℝ≥0∞)^2))
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (label_nonneg ..),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (cap_pos h i).le,
    ENNReal.ofReal_inv_of_pos (by positivity)]
  simp only [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  ring

public lemma sum_cost (h : ℕ) :
    (∑ _ : Slot h, ENNReal.ofReal (budget (depth h)^2 * (scale h)^2) * NNReal.pi^2)
      ≤ ENNReal.ofReal (envelope h) * NNReal.pi^2 := by
  have U : (Fintype.card (Slot h):ℝ)*(budget (depth h)^2 * (scale h)^2) ≤
      envelope h := by
    rw [slots,envelope]
    push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
        (by linarith only [sq_nonneg (depth h:ℝ)])) (sq_nonneg _)) (sq_nonneg _)
  have Q := ENNReal.ofReal_le_ofReal U
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast] at Q
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_left Q _
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
