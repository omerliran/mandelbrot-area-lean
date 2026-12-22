module

public import MandelbrotArea.SurgeryMeanReturnHit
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
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A degree independent logarithmic majorant for the test
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace MeanReturn
open Real (circleAverage)
open CircuitJet
open JetCut
open scoped Classical
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
public lemma exp_one_pow (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := by
  simpa only [← Real.exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1) n

public lemma integral_fixed (x : ℂ) (p : 0 < R) (b : ℝ) :
    (∫ _z in ball x R, b) = R^2*π*b := by
  rw [setIntegral_const,measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal p.le,ENNReal.coe_toReal,NNReal.coe_real_pi,
    smul_eq_mul]

public lemma majorant (v : 1/4096 ≤ ‖dyn x n‖) (z : ℂ) :
    ‖dyn z n‖^2 ≤ ‖dyn x n‖^2 * Real.exp (2*(12+expense n z)) ∧
      0 ≤ 2*(12+expense n z) := by
  have e : 4096 ≤ Real.exp 12 := by have h := exp_one_pow 12; norm_num at h; exact h
  have b : 1 ≤ ‖dyn x n‖ * Real.exp 12 := by
    have d := mul_le_mul v e (by norm_num) (norm_nonneg _)
    linarith
  have h : ‖dyn z n‖ ≤ Real.exp (expense n z) := by
    unfold expense
    rw [exp_growth]
    exact le_max_right ..
  constructor
  · rw [two_mul,Real.exp_add,← sq,← mul_pow, Real.exp_add,← mul_assoc]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.trans
      (le_mul_of_one_le_left (Real.exp_pos _).le b)) _
  · have a : 0 ≤ expense n z := growth_nonneg _ _
    linarith
end MeanReturn

end
end MandelbrotArea.Periods.Surgery
