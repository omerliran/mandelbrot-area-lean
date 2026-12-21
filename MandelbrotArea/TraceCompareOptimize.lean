module

public import MandelbrotArea.TraceComparePower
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
# Interpolation of a geometric sequence of thresholds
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

/-- A bound at a geometric list of thresholds gives a single
power law. The initial threshold and large sets cost one constant. -/
public theorem optimize {M y : ℝ} (a : 0 < y) (b : y < 1)
    (k p q : ℕ) (u : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → s ≤ M →
      (∀ n ≥ k, t ≤ y^n → s^p ≤ (y^n)^q) → s^p ≤ C * t^q := by
  let A := M^p / (y^k)^q
  let B := (y^q)⁻¹
  have g : 0 < B := by unfold B;positivity
  refine ⟨max A B,g.trans_le (le_max_right ..),?_⟩
  intro s t v w f h
  rcases w.eq_or_lt with rfl|d
  · rw [zero_pow u.ne',mul_zero]
    have T := (tendsto_pow_atTop_nhds_zero_of_lt_one a.le b).pow q
    rw [zero_pow u.ne'] at T
    apply ge_of_tendsto T
    filter_upwards [eventually_ge_atTop k] with i j using h i j (by positivity)
  by_cases e : y^k ≤ t
  · refine (pow_le_pow_left₀ v f p).trans ?_
    have E : M^p = A * (y^k)^q := (div_mul_cancel₀ _ (by positivity)).symm
    rw [E]
    exact mul_le_mul (le_max_left ..) (pow_le_pow_left₀ (by positivity) e q)
      (by positivity) (g.le.trans (le_max_right ..))
  have E := (not_le.mp e).le
  obtain ⟨n,l,m⟩ := exists_nat_pow_near_of_lt_one d (E.trans (pow_le_one₀ a.le b.le)) a b
  have i : k ≤ n := by
    by_contra! o
    exact l.not_ge (E.trans (pow_le_pow_of_le_one a.le b.le o))
  have j := pow_le_pow_left₀ (by positivity) l.le q
  rw [pow_succ',mul_pow] at j
  refine (h n i m).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_max_right A B) (by positivity : 0 ≤ t^q)))
  unfold B
  exact (le_inv_mul_iff₀ (by positivity)).mpr j
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
