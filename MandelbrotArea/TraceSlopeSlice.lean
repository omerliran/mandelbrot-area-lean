module

public import MandelbrotArea.TraceSlopeDebt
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
# Integrating the horizontal error over each parameter fiber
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

public lemma debt_slice (i : Slot h) (e : ‖c‖ ≤ 3) (l : depth h ≤ n) :
    (∫⁻ x : ℂ, debt n h i (c,x)) ≤ due n h i c := by
  have b := piece_borel c n h i
  have V := allowance i (S:=Compare.piece c n h i)
    (fun _ k ↦ ⟨start (confined e l k.1),k.2⟩)
  have J := Fiber.weighted (fun x ↦ iterate_entire c (length h i) x (mem_univ _))
    b (fee_borel ..) (target_borel c n h i) V
  unfold Compare.target at J
  rw [lintegral_indicator measurableSet_closedBall] at J
  have G : (fun x ↦ debt n h i (c,x)) =
      (Compare.piece c n h i).indicator (fun x ↦ debt n h i (c,x)) := by
    funext x
    by_cases v : x ∈ Compare.piece c n h i
    · rw [indicator_of_mem v]
    rw [indicator_of_notMem v,debt,indicator_of_notMem
      (show (c,x) ∉ {p : P | p.2 ∈ Compare.piece p.1 n h i} from v)]
  rw [G,lintegral_indicator b]
  have D := setLIntegral_mono' (μ:=volume) b (fun _ v ↦ (one i e l v).le)
  rw [lintegral_const_mul' _ _ (by finiteness)] at D
  exact D.trans (mul_le_mul_right J _)

@[expose] public def totalDebt (n h : ℕ) (p : P) := ∑ i : Slot h, debt n h i p

public lemma measurable_debt (n h : ℕ) : Measurable (totalDebt n h) :=
  Finset.measurable_fun_sum _ (fun i _ ↦ debt_borel n h i)
end Slope
end Tube

end
end MandelbrotArea.Periods.Backward
