module

public import MandelbrotArea.SurgeryRadialBound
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
# Logarithmic growth of chart distortion
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Surgery
noncomputable section

namespace Copies

variable {c x y z w v a u : ℂ} {n i j m : ℕ}
  {r R t b s τ L C P B K ε δ k : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h H : ℂ ≃ₜ ℂ} {V : ↑components}
  {D : PlaneMap}

open Complex (I)

@[expose] public def price := 32 * π * Distortion.rate (1/4)

public lemma price_pos : 0 < price :=
  mul_pos (by positivity) (Distortion.rate_pos (by norm_num))

public lemma factor_sq (p : 0 ≤ K) : factor K ^ 2 ≤ 4*Real.exp (price*K) := by
  let w := Distortion.rate (1/4)*(16*π*K)/2
  have a : growth K = Real.exp w := rfl
  have b : 1 ≤ growth K := Real.one_le_exp
    (div_nonneg (mul_nonneg (Distortion.rate_pos (by norm_num)).le (by positivity))
      (by norm_num))
  have u : factor K ≤ 2*(growth K)^2 := by
    rw [factor,two_mul,sq,add_mul,one_mul]
    exact add_le_add (le_mul_of_one_le_left (growth_pos _).le b) le_rfl
  refine (pow_le_pow_left₀ (factor_pos K).le u 2).trans_eq ?_
  rw [mul_pow,show (2:ℝ)^2=4 by norm_num,a,sq,sq,←Real.exp_add,←Real.exp_add]
  congr 2
  unfold w price
  ring

public lemma price_bound (p : 0 ≤ K) (v : 0 < R) (b : price*K ≤ B + Real.log R) :
    factor K ^ 2 ≤ (4*Real.exp B) * R := by
  have t := (factor_sq p).trans (mul_le_mul_of_nonneg_left
    (Real.exp_monotone b) (by norm_num))
  rwa [Real.exp_add,Real.exp_log v,← mul_assoc] at t
end Copies
end
end MandelbrotArea.Periods.Surgery
