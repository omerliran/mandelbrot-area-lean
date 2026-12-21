module

public import MandelbrotArea.TraceTubeFactor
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
# An integrable bound for each label after simultaneous parameter integration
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

open MeasureTheory
open scoped ENNReal Classical
variable {S U : Set ℂ} {P : ℕ → Set ℂ} {Y : ℂ → ℝ≥0∞}

@[expose] public def cost (n h : ℕ) :=
  (36*(depth h:ℝ)^2+18)*(budget (depth h)^2 * (2:ℝ)^n * scale h^2)

public lemma cost_pos (n h : ℕ) : 0 < cost n h := by
  have := budget_pos (depth h)
  have := scale_pos h
  unfold cost
  positivity

public lemma combine (l : depth h ≤ n) (i : Slot h) :
    base n h * volume (closedBall (0:ℂ) 3) + charge (loss h (order h i)) *
      ((2:ℝ≥0∞)^(n-length h i)*NNReal.pi*(ENNReal.ofReal (cap h i)^2*NNReal.pi)) ≤
        ENNReal.ofReal (cost n h) * NNReal.pi ^ 2 := by
  have P : 2*total h^2 * (2*(2:ℝ)^(n-depth h))*3^2 +
      2*loss h (order h i)^2 * 2^(n-length h i) * cap h i^2 ≤ cost n h := by
    unfold cost
    linarith only [earlier_cost l,saving l i]
  refine le_trans (le_of_eq ?_) (mul_le_mul_left (ENNReal.ofReal_le_ofReal P)
    ((NNReal.pi:ℝ≥0∞)^2))
  rw [base,Complex.volume_closedBall,charge,charge,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (cap_pos h i).le,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3)]
  simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  ring

public theorem label_bound (l : depth h ≤ n) (i : Slot h) :
    (∫⁻ c in closedBall (0:ℂ) 3, major n h i c) ≤
      ENNReal.ofReal (cost n h) * NNReal.pi ^ 2 := by
  unfold major tail
  rw [lintegral_add_left measurable_const,setLIntegral_const,
    lintegral_const_mul' _ _ (show charge (loss h (order h i)) ≠ ∞
      from ENNReal.ofReal_ne_top)]
  exact (add_le_add le_rfl (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans
    (whole _ _)) _)).trans (combine l i)
end Tube

end
end MandelbrotArea.Periods.Backward
