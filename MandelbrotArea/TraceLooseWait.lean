module

public import MandelbrotArea.TraceLooseVisits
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
# Absorbing the post count into any exponential rate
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
namespace Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {T : ℕ}

/-- Choose a fixed waiting time for a fixed exponential allowance. -/
public structure Wait (L r : ℝ) (T : ℕ) : Prop where
  base : 1 < L
  pos : 0 < r
  steps : 0 < T
  room : 512 ≤ L^T
  size : 2*6^T*r ≤ 1

public lemma choose (p : 1 < L) : ∃ δ : ℝ, ∃ T : ℕ, Wait L δ T ∧ δ ≤ 1 := by
  obtain ⟨T,b⟩ := pow_unbounded_of_one_lt 512 p
  have t : 0 < T := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,pow_zero] at b;norm_num at b
  have e : 1 ≤ 2*(6:ℝ)^T :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  refine ⟨(2*(6:ℝ)^T)⁻¹,T,⟨p,by positivity,t,b.le,?_⟩,inv_le_one_of_one_le₀ e⟩
  exact (mul_inv_cancel₀ (by positivity)).le

public lemma Wait.smaller (H : Wait L δ T) (a : 0 < r) (u : r ≤ δ) : Wait L r T :=
  ⟨H.base,a,H.steps,H.room,(mul_le_mul_of_nonneg_left u (by positivity)).trans H.size⟩

public lemma Wait.price (H : Wait L r T) (b : k ≤ n/T) :
    (512:ℝ)^k ≤ L^n := by
  refine (pow_le_pow_left₀ (by norm_num) H.room _).trans ?_
  rw [← pow_mul,mul_comm]
  exact pow_le_pow_right₀ H.base.le ((Nat.le_div_iff_mul_le H.steps).mp b)

public lemma Wait.discharge (H : Wait L r T) (b : k ≤ n/T) (l : T ≤ n) :
    16*(32:ℝ)^k ≤ L^n := by
  rcases k.eq_zero_or_pos with rfl|p
  · rw [pow_zero,mul_one]
    exact (le_trans (by norm_num) H.room).trans (pow_le_pow_right₀ H.base.le l)
  refine le_trans ?_ (H.price b)
  rw [show (512:ℝ) = 16*32 by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) p) (by positivity)
end Loose
end Tube

end
end MandelbrotArea.Periods.Backward
