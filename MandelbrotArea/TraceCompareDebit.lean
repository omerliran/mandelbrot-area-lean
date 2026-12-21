module

public import MandelbrotArea.TraceCompareResidual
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
# The terminal Jacobian controls the remaining positive part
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

public theorem transfer (l : m ≤ n) (p : ‖(quad c)^[n] z‖ ≤ 1)
    (q : ‖response c z m‖ < total h * ‖mulAt c z m‖) :
    residual n h (c,z) ≤
      ((2:ℝ≥0∞)^n)⁻¹ * param (n-m) c ((quad c)^[m] z) := by
  have a : ‖(quad c)^[n-m] ((quad c)^[m] z)‖ ≤ 1 := by
    rwa [← iterate_add_apply,Nat.sub_add_cancel l]
  have W : Weak.weight (poly n (c,z)) ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (sq_nonneg _))
  have R := mul_le_mul_of_nonneg_left (split_norm l q)
    (show 0 ≤ ((2:ℝ)^n)⁻¹ * Weak.weight (poly n (c,z)) by unfold Weak.weight;positivity)
  have T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left W
    (by positivity : 0 ≤ ((2:ℝ)^n)⁻¹)) (sq_nonneg ‖response c ((quad c)^[m] z) (n-m)‖)
  rw [residual,param,diskMass,ite_eq_left a,one_mul,jac,portion_eq,portion_eq,
    Green.left,Green.right,← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_pow
      (by norm_num : (0:ℝ) ≤ 2),← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only
  linarith only [R,T]

public lemma cancel {u : ℂ} (k : u ≠ 0) :
    jac u * ENNReal.ofReal (‖u‖⁻¹ ^ 2) = 1 := by
  have p := norm_pos_iff.mpr k
  rw [jac,← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow,mul_inv_cancel₀ p.ne',
    one_pow,ENNReal.ofReal_one]
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
