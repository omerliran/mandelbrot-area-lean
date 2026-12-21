module

public import MandelbrotArea.SurgeryShadowIdentity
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
/-!
# The one-step error is quadratic in the coefficient
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Shadow

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}

public lemma one (e : y = z+g*z^2+d) (p : ‖g‖ ≤ 1)
    (f : ‖z‖ ≤ 1/8) (h : ‖d‖ ≤ 1/1024) : ‖y‖ ≤ 1/4 := by
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have J := norm_add_le z (g*z^2)
  rw [norm_mul,norm_pow] at J
  linarith only [J,h,f,mul_le_mul p (pow_le_pow_left₀ (norm_nonneg _) f 2)
    (sq_nonneg _) zero_le_one]

public lemma advance (e : y = z+g*z^2+d) (p : ‖g‖ ≤ 1)
    (f : ‖z‖ ≤ 1/8) (h : ‖y‖ ≤ 1/4) (l : ‖b‖ ≤ 1) (k : ‖b+g‖ ≤ 1) :
    ‖straight (b+g) y - straight b z‖ ≤ 4*‖d‖+‖g‖^2/256 := by
  have a := bottom l (show ‖z‖ ≤ 1/4 by linarith only [f])
  have b₁ := bottom k h
  have v : 1+b*z ≠ 0 := norm_pos_iff.mp (by linarith only [a])
  have w : 1+(b+g)*y ≠ 0 := norm_pos_iff.mp (by linarith only [b₁])
  have d₀ := mul_le_mul a b₁ (by norm_num) (norm_nonneg _)
  have m : ‖1-g*z‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_mul]
    linarith only [mul_le_mul p f (norm_nonneg _) zero_le_one]
  rw [straight_step e v w,norm_div,norm_mul (1+b*z),
    div_le_iff₀ (by linarith only [d₀])]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow,norm_pow]
  linarith only [mul_le_mul_of_nonneg_left m (norm_nonneg d),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) f 3) (sq_nonneg ‖g‖),
    mul_le_mul_of_nonneg_left d₀ (show 0 ≤ 4*‖d‖+‖g‖^2/256 by positivity),
    norm_nonneg d,sq_nonneg ‖g‖]
end Shadow

end
end MandelbrotArea.Periods.Surgery
