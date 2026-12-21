module

public import MandelbrotArea.TraceSlopeCost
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
# Slopes close to a finite derivative quotient have small directional cost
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
namespace Slope
open Weak Green Directional Fiber Compare
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

variable {ε : ℝ} {e p : P} {I : Filter ℕ}

public lemma chain (l : m ≤ n)
    (q : ‖response c z m + w * mulAt c z m‖ < ε * ‖mulAt c z m‖) :
    ‖response c z n + w * mulAt c z n‖^2 / 2 ≤
      ‖response c ((quad c)^[m] z) (n-m)‖^2 +
        (2 * ε^2) * (‖mulAt c z n‖^2 / 2) := by
  have B := Tube.split c z m (n-m)
  rw [Nat.add_sub_of_le l] at B
  let f := mulAt c ((quad c)^[m] z) (n-m)
  let g := response c ((quad c)^[m] z) (n-m)
  have a : response c z n + w * mulAt c z n =
      g + f * (response c z m + w * mulAt c z m) := by
    unfold f g
    rw [B.1,B.2]
    ring
  rw [a,B.1,norm_mul]
  have u := norm_add_le g (f * (response c z m + w * mulAt c z m))
  rw [norm_mul] at u
  have D := u.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left q.le (norm_nonneg _)))
  change _ ≤ ‖g‖^2 + (2 * ε^2) * ((‖f‖ * ‖mulAt c z m‖)^2 / 2)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) D 2,
    sq_nonneg (‖g‖ - ‖f‖ * (ε * ‖mulAt c z m‖))]

public lemma horizontal (l : m ≤ n) (p : ‖(quad c)^[n] z‖ ≤ 1)
    (q : ‖response c z m + w * mulAt c z m‖ < ε * ‖mulAt c z m‖) :
    ENNReal.ofReal (portion (1,w) n (c,z)) ≤
      ENNReal.ofReal (2*ε^2) * ENNReal.ofReal (portion (0,1) n (c,z)) +
        ((2:ℝ≥0∞)^n)⁻¹ * param (n-m) c ((quad c)^[m] z) := by
  have a : ‖(quad c)^[n-m] ((quad c)^[m] z)‖ ≤ 1 := by
    rwa [← iterate_add_apply,Nat.sub_add_cancel l]
  have W : Weak.weight (poly n (c,z)) ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (sq_nonneg _))
  have R := mul_le_mul_of_nonneg_left (chain l q)
    (show 0 ≤ ((2:ℝ)^n)⁻¹ * Weak.weight (poly n (c,z)) by unfold Weak.weight;positivity)
  have T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left W
    (by positivity : 0 ≤ ((2:ℝ)^n)⁻¹)) (sq_nonneg ‖response c ((quad c)^[m] z) (n-m)‖)
  rw [← ENNReal.ofReal_mul (by positivity),param,diskMass,ite_eq_left a,one_mul,jac,portion_eq,
    portion_eq,Directional.expand,Green.left,Green.right,← ENNReal.ofReal_ofNat (n:=2),
    ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_inv_of_pos (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) (by unfold Weak.weight;positivity))
      (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only
  rw [one_mul]
  linarith only [R,T]
end Slope
end Tube

end
end MandelbrotArea.Periods.Backward
