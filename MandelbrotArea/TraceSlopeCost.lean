module

public import MandelbrotArea.TraceSlopeSlice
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
# A uniform bound on the joint integral of the directional error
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

public lemma domain_integral (f : P → ℝ≥0∞) (b : Measurable f) :
    (∫⁻ p in Wide.domain, f p) =
      ∫⁻ c in ball (0:ℂ) 3, ∫⁻ z : ℂ, f (c,z) := by
  change (∫⁻ p in Wide.domain, f p ∂(volume.prod volume)) = _
  rw [← lintegral_indicator Wide.domain_open.measurableSet,
    lintegral_prod _ (b.indicator Wide.domain_open.measurableSet).aemeasurable,
    ← lintegral_indicator measurableSet_ball]
  apply lintegral_congr
  intro c
  by_cases l : c ∈ ball (0:ℂ) 3
  · simp [Set.indicator,Wide.domain,l,mem_ball_zero_iff.mp l]
  have d : ¬ ‖c‖ < 3 := mt mem_ball_zero_iff.mpr l
  simp [Set.indicator,Wide.domain,d,l]

public theorem total_bound (u : 0 < h) (l : depth h ≤ n) :
    (∫⁻ p in Wide.domain, totalDebt n h p) ≤ small h := by
  rw [domain_integral _ (measurable_debt n h)]
  have Y : Measurable (fun c ↦ ∑ i : Slot h, due n h i c) :=
    Finset.measurable_fun_sum _ (fun i _ ↦ due_borel n h i)
  have x (c : ℂ) (m : c ∈ ball (0:ℂ) 3) :
      (∫⁻ z : ℂ, totalDebt n h (c,z)) ≤ ∑ i : Slot h, due n h i c := by
    unfold totalDebt
    rw [lintegral_finsetSum _ (f:=fun i z ↦ debt n h i (c,z))
      (fun i _ ↦ (debt_borel n h i).comp (measurable_const.prodMk measurable_id))]
    exact Finset.sum_le_sum (fun i _ ↦ debt_slice i (mem_ball_zero_iff.mp m).le l)
  refine (setLIntegral_mono Y x).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_finsetSum _ (f:=due n h) (fun i _ ↦ due_borel n h i)]
  exact le_trans (Finset.sum_le_sum (fun i _ ↦ due_integral u l i)) (sum_cost h)
end Slope
end Tube

end
end MandelbrotArea.Periods.Backward
