module

public import MandelbrotArea.TraceSlopeGlobal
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
# Vanishing of both error bounds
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

variable {ν : Measure P} {F : ℕ → Measure P} {J : Ultrafilter ℕ} {X Y : Set P}

public lemma small_zero : Tendsto small atTop (𝓝 0) := by
  have k : Tendsto envelope atTop (𝓝 0) :=
    squeeze_zero (fun i ↦ (envelope_pos _).le)
      (fun i ↦ le_mul_of_one_le_left (envelope_pos _).le
        (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num))) Tube.summable.tendsto_atTop_zero
  have v := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal k)
    (Or.inr (show (NNReal.pi:ℝ≥0∞)^2 ≠ ∞ by finiteness))
  rw [ENNReal.ofReal_zero,zero_mul] at v
  exact v

public lemma budget_zero : Tendsto priceLimit (𝓝[>] 0) (𝓝 0) := by
  have k : Tendsto (fun ε : ℝ ↦ 2 * ε^2) (𝓝[>] 0) (𝓝 0) := by
    have a : Continuous (fun ε : ℝ ↦ 2 * ε^2) := by fun_prop
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ)) (a.tendsto 0))
  have v := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal k)
    (Or.inr (show (NNReal.pi:ℝ≥0∞) * volume (ball (0:ℂ) 3) ≠ ∞ from
      ENNReal.mul_ne_top (by finiteness) measure_ball_lt_top.ne))
  rw [ENNReal.ofReal_zero,zero_mul] at v
  exact v
end Slope
end Tube

end
end MandelbrotArea.Periods.Backward
