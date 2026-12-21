module

public import MandelbrotArea.TraceCompareDue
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
# The global residual bound for both stopping rules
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

public lemma fubini (n h : ℕ) :
    (∫⁻ p in Wide.domain ∩ Gate h, residual n h p) =
       ∫⁻ c in ball (0:ℂ) 3, ∫⁻ z in {z | (c,z) ∈ Gate h}, residual n h (c,z) := by
  have D := Wide.domain_open.measurableSet.inter (gate_open h).measurableSet
  change (∫⁻ p in Wide.domain ∩ Gate h, residual n h p ∂(volume.prod volume)) = _
  rw [← lintegral_indicator D,lintegral_prod _ ((measurable_residual n h).indicator D).aemeasurable,
    ← lintegral_indicator measurableSet_ball]
  apply lintegral_congr
  intro c
  by_cases l : c ∈ ball (0:ℂ) 3
  · have O : MeasurableSet {z | (c,z) ∈ Gate h} := ((gate_open h).preimage
      (continuous_const.prodMk continuous_id)).measurableSet
    rw [indicator_of_mem l,← lintegral_indicator O]
    apply lintegral_congr
    intro z
    simp [Set.indicator,Wide.domain,mem_ball_zero_iff.mp l]
  have d : ¬ ‖c‖ < 3 := mt mem_ball_zero_iff.mpr l
  simp [Set.indicator,Wide.domain,d]

@[expose] public def small (h : ℕ) := ENNReal.ofReal (envelope h) * NNReal.pi^2

public theorem integral_bound (u : 0 < h) (l : 2*depth h ≤ n) :
    (∫⁻ p in Wide.domain ∩ Gate h, residual n h p) ≤ small h := by
  rw [fubini]
  have V : Measurable (fun c ↦ ∑ i : Slot h, due n h i c) :=
    Finset.measurable_fun_sum _ (fun i _ ↦ due_borel n h i)
  refine (setLIntegral_mono V (fun _ m ↦ slice (mem_ball_zero_iff.mp m).le l)).trans
    ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_finsetSum _ (f:=due n h) (fun i _ ↦ due_borel n h i)]
  exact le_trans (Finset.sum_le_sum (fun i _ ↦ due_integral u (by omega : depth h ≤ n) i))
    (sum_cost h)
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
