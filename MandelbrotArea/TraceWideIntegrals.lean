module

public import MandelbrotArea.TraceWidePiece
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
# Joint bounds on the restricted phase and parameter integrals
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
namespace Wide
open Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ}

public theorem tube
    (e : ∀ c ∈ S, ‖c‖ ≤ 3) (l : depth h ≤ n) (Z : ℂ → ℂ) :
    (∫⁻ c in S, ∫⁻ z in patch c (Z c) h, param n c z) ≤
      (2:ℝ≥0∞)^n * ENNReal.ofReal (envelope h) * NNReal.pi ^ 2 := by
  have k : S ⊆ closedBall (0:ℂ) 3 := fun c m ↦ mem_closedBall_zero_iff.mpr (e c m)
  have V : Measurable (fun c ↦ ∑ i : Slot h, major n h i c) :=
    Finset.measurable_fun_sum _ (fun i _ ↦ measurable_major n h i)
  refine (setLIntegral_mono V (fun c m ↦ local_bound (e c m) l (Z c))).trans
    ((lintegral_mono_set k).trans ?_)
  rw [lintegral_finsetSum _ (f:=major n h) (fun i _ ↦ measurable_major n h i),
    ← normalize]
  exact Finset.sum_le_sum fun i _ ↦ label_bound l i

public theorem phase_tube
    (e : ∀ c ∈ S, ‖c‖ ≤ 3) (l : depth h ≤ n) (Z : ℂ → ℂ) :
    (∫⁻ c in S, ∫⁻ z in patch c (Z c) h, phase n c z) ≤
      (2:ℝ≥0∞)^n * ENNReal.ofReal (envelope h) * NNReal.pi ^ 2 := by
  have k : S ⊆ closedBall (0:ℂ) 3 := fun c m ↦ mem_closedBall_zero_iff.mpr (e c m)
  refine (setLIntegral_mono measurable_const (fun c m ↦
    phase_bound (e c m) l (Z c))).trans ((lintegral_mono_set k).trans ?_)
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
end Wide
end Tube

end
end MandelbrotArea.Periods.Backward
