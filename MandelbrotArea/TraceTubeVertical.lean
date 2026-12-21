module

public import MandelbrotArea.TraceTubeEstimate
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
# The same normalized bound for the vertical density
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

public lemma absorb (h : ℕ) : 18 * scale h^2 ≤ envelope h := by
  have v : 1 ≤ (depth h:ℝ)*128+1 := by
    exact le_add_of_nonneg_left (by positivity)
  have a : (18:ℝ) ≤ 36*(depth h:ℝ)^2+18 := le_add_of_nonneg_left (by positivity)
  have f : 18 ≤ ((depth h:ℝ)*128+1)*(36*(depth h:ℝ)^2+18) :=
    a.trans (le_mul_of_one_le_left (by positivity) v)
  exact mul_le_mul_of_nonneg_right (f.trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (budget_one (depth h))))) (sq_nonneg _)

public lemma scale_cancel (l : depth h ≤ n) :
    (2:ℝ)^(n-depth h) ≤ 2^n*scale h^2 := by
  calc
    _ = 2^n * (scale h)^1024 := by
      rw [scale,inv_pow,← pow_mul,Nat.mul_comm h 1024,← div_eq_mul_inv,
        eq_div_iff (by positivity),← pow_add,← depth,Nat.sub_add_cancel l]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (scale_pos h).le (scale_le h) (by decide)) (by positivity)

public theorem phase_tube (u : 0 < h) (s : ∀ c ∈ S, NoShort c (depth h))
    (e : ∀ c ∈ S, ‖c‖ ≤ 3) (l : depth h ≤ n) (Z : ℂ → ℂ) :
    (∫⁻ c in S, ∫⁻ z in ball (Z c) (radius h), phase n c z) ≤
      (2:ℝ≥0∞)^n * ENNReal.ofReal (envelope h) * NNReal.pi ^ 2 := by
  have k : S ⊆ closedBall (0:ℂ) 3 := fun c m ↦ mem_closedBall_zero_iff.mpr (e c m)
  refine (setLIntegral_mono measurable_const (fun c m ↦
    phase_bound u (s c m) (e c m) l (Z c))).trans ((lintegral_mono_set k).trans ?_)
  have G : 18*(2:ℝ)^(n-depth h) ≤ 2^n * envelope h := by
    linarith only [scale_cancel l,mul_le_mul_of_nonneg_left (absorb h)
      (show (0:ℝ) ≤ 2^n by positivity)]
  have A := mul_le_mul_left (ENNReal.ofReal_le_ofReal G) ((NNReal.pi:ℝ≥0∞)^2)
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)] at A
  rw [setLIntegral_const,Complex.volume_closedBall]
  simp only [ENNReal.ofReal_ofNat] at A ⊢
  exact le_trans (le_of_eq (by ring)) A
end Tube

end
end MandelbrotArea.Periods.Backward
