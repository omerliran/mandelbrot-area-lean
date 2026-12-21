module

public import MandelbrotArea.TraceCompareOptimize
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
# Power comparison for arbitrary subsets over the full parameter disk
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

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

/-- In the usual power notation every rational exponent in (0,1/257)
is allowed. The estimate is uniform over all trace limits. -/
public theorem power (p q : ℕ) (u : 0 < q) (e : 257*q < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Space} {V : Family}, System μ V →
      ∀ {K : Set P}, K ⊆ Wide.domain → (horiz V).real K ^ p ≤ C * (vert V).real K ^ q := by
  obtain ⟨k,D⟩ := eventually_atTop.mp (balanced.and (absorbed p q e))
  let y := (1/2:ℝ)^514
  have a : 0 < y := by unfold y;positivity
  have b : y < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by decide)
  obtain ⟨C,T,Q⟩ := optimize (M:=32*squarePi)
    a b k p q u
  refine ⟨C,T,?_⟩
  intro μ V H K v
  apply Q measureReal_nonneg measureReal_nonneg (bounded H v)
  intro n f t
  have w : y^n = (scale n)^514 := by
    unfold y
    rw [scale,one_div,← pow_mul,Nat.mul_comm,pow_mul,inv_pow]
  rw [w] at t ⊢
  exact (pow_le_pow_left₀ measureReal_nonneg ((D n f).1 H v t) p).trans (D n f).2

public theorem null (H : System μ V) (v : K ⊆ Wide.domain) (z : vert V K = 0) :
    horiz V K = 0 := by
  obtain ⟨C,_,B⟩ := power 258 1 (by decide) (by decide)
  have E := B H v
  rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr z,pow_one,mul_zero] at E
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  by_contra a
  exact E.not_gt (pow_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm a)) _)

public theorem absolute (H : System μ V) :
    (horiz V).restrict Wide.domain ≪ (vert V).restrict Wide.domain := by
  intro K e
  rw [Measure.restrict_apply' Wide.domain_open.measurableSet] at e ⊢
  exact null H inter_subset_right e
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
