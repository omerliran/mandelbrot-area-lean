module

public import MandelbrotArea.FaberBoundary
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Principal part and its reflection on a circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w a b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

/-- A principal part of a single order. -/
@[expose] public def singular (d : ℕ) (f : ℂ → ℂ) (z : ℂ) := (z^d)⁻¹+f z

public lemma singular_deriv (p : z ≠ 0) (a : AnalyticAt ℂ f z) (d : ℕ) :
    z*deriv (singular d f) z = -(d:ℂ)*(z^d)⁻¹ + z*deriv f z := by
  have E := (((hasDerivAt_id' z).fun_pow d).fun_inv
    (pow_ne_zero _ p)).add a.differentiableAt.hasDerivAt
  have H : deriv (singular d f) z = _ := E.deriv
  rw [H]
  cases d with
  | zero => simp
  | succ d =>
    rw [Nat.add_sub_cancel,pow_succ]
    field_simp
    ring

public lemma boundary_power (h : z ∈ sphere (0:ℂ) R) (p : 0 < R) (d : ℕ) :
    conj ((z^d)⁻¹) = z^d/((R:ℂ)^2)^d ∧
    (z^d)⁻¹ = conj (z^d)/((R:ℂ)^2)^d := by
  have E : z^d * conj (z^d) = ((R:ℂ)^2)^d := by
    rw [map_pow,← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp h,Complex.ofReal_pow]
  have q : ((R:ℂ)^2)^d ≠ 0 := by exact pow_ne_zero _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr p.ne'))
  have v := mul_ne_zero_iff.mp (E.symm ▸ q : z^d * conj (z^d) ≠ 0)
  rw [map_inv₀]
  constructor
  · rw [← E];field_simp [v.1,v.2]
  apply (eq_div_iff q).mpr
  rw [← E,← mul_assoc,inv_mul_cancel₀ v.1,one_mul]
end
end MandelbrotArea.Faber
