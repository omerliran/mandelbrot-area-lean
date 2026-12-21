module

public import MandelbrotArea.TraceCompareLabel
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
# Subtracting the phase density before bounding the horizontal tail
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

@[expose] public def rate (h : ℕ) := 2*(total h)^2

/-- Part of the horizontal mass left after billing a multiple of
the vertical mass at the same point. -/
@[expose] public def residual (n h : ℕ) (p : ℂ × ℂ) :=
  ENNReal.ofReal (portion (1,0) n p - rate h * portion (0,1) n p)

public lemma measurable_residual (n h : ℕ) : Measurable (residual n h) :=
  ((continuous_portion _ n).sub
    (continuous_const.mul (continuous_portion _ n))).measurable.ennreal_ofReal

public lemma rate_nonneg (h : ℕ) : 0 ≤ rate h := by unfold rate; positivity

public lemma separate (n h : ℕ) (p : ℂ × ℂ) :
    ENNReal.ofReal (portion (1,0) n p) ≤ ENNReal.ofReal (rate h) *
      ENNReal.ofReal (portion (0,1) n p) + residual n h p := by
  rw [← ENNReal.ofReal_mul (rate_nonneg h),residual]
  refine le_trans (le_of_eq ?_) ENNReal.ofReal_add_le
  rw [add_sub_cancel]

public lemma vanish (h : ℕ) (u : ¬ ‖(quad c)^[n] z‖ ≤ 1) :
    residual n h (c,z) = 0 := by
  have M : Weak.weight (poly n (c,z)) = 0 := by
    rw [Weak.weight,max_eq_left]
    change 1 - ‖(quad c)^[n] z‖^2 ≤ 0
    exact sub_nonpos.mpr (one_le_pow₀ (not_le.mp u).le)
  simp [residual,portion_eq,M]

public lemma split_norm (l : m ≤ n)
    (q : ‖response c z m‖ < total h * ‖mulAt c z m‖) :
    ‖response c z n‖^2/2 ≤ ‖response c ((quad c)^[m] z) (n-m)‖^2 +
      rate h * (‖mulAt c z n‖^2/2) := by
  have B := Tube.split c z m (n-m)
  rw [Nat.add_sub_of_le l] at B
  rw [B.1,B.2,norm_mul,rate]
  have u := norm_add_le (response c ((quad c)^[m] z) (n-m))
    (mulAt c ((quad c)^[m] z) (n-m) * response c z m)
  rw [norm_mul] at u
  have D := u.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left q.le (norm_nonneg _)))
  linarith only [pow_le_pow_left₀ (norm_nonneg _) D 2,
    sq_nonneg (‖response c ((quad c)^[m] z) (n-m)‖ -
      ‖mulAt c ((quad c)^[m] z) (n-m)‖*(total h * ‖mulAt c z m‖))]
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
