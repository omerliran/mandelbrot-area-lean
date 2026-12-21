module

public import MandelbrotArea.TraceFiberSum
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
# Linear control of the quadratic remainder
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
namespace Fiber
open Loose Wide
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {P : ℕ → Set ℂ} {X Y : ℂ → ℝ≥0∞} {B : ℝ≥0∞}

/-- A linear allowance for the relative error, up to time n. -/
@[expose] public def factor (n i : ℕ) : ℝ := 2*((n:ℝ)+1)+i

public lemma factor_ge (n i : ℕ) : 2 ≤ factor n i := by
  unfold factor
  linarith only [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) i]

public lemma factor_le (l : i ≤ n) : factor n i ^ 2 ≤ 9*((n:ℝ)+1)^2 := by
  rw [show (9:ℝ) = 3^2 by norm_num,← mul_pow]
  apply pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 2).trans (factor_ge _ _))
  unfold factor
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr l]

public lemma local_bound {D : ℝ} (l : i ≤ n) (u : 0 ≤ r) (e : 0 ≤ D)
    (w : 9*((n:ℝ)+1)^2*(r*D) ≤ b) : factor n i * r * D ≤ b := by
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg u e)) w
  apply le_trans _ (factor_le l)
  nlinarith only [factor_ge n i]

public lemma absorb {D x : ℝ}
    (l : i ≤ n) (u : 0 ≤ r) (e : 0 ≤ D) (a : 0 ≤ d) (k : 0 ≤ x)
    (w : 9*((n:ℝ)+1)^2*(r*D) ≤ b) (p : b ≤ x) (q : d ≤ factor n i * r * D) :
    2*x*d + d^2 ≤ factor n (i+1) * r * (2*x*D) := by
  have y := (mul_le_mul_of_nonneg_right (factor_le l) (mul_nonneg u e)).trans (w.trans p)
  have F : factor n (i+1) = factor n i + 1 := by unfold factor;push_cast;ring
  rw [F]
  linarith only [mul_le_mul_of_nonneg_left q k,pow_le_pow_left₀ a q 2,
    mul_le_mul_of_nonneg_right y (mul_nonneg u e),mul_nonneg k (mul_nonneg u e)]
end Fiber
end Tube

end
end MandelbrotArea.Periods.Backward
