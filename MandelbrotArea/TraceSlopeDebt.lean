module

public import MandelbrotArea.TraceCompareTotalMass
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
# The sum of the horizontal costs for all admissible stops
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

/-- Horizontal cost after cancelling the response of a chosen initial
segment. This quantity is shared by all nearby directions. -/
@[expose] public def debt (n h : ℕ) (i : Slot h) : P → ℝ≥0∞ :=
  {p : P | p.2 ∈ Compare.piece p.1 n h i}.indicator (fun p ↦
    ((2:ℝ≥0∞)^n)⁻¹ * param (n-length h i) p.1 ((quad p.1)^[length h i] p.2))

public lemma debt_borel (n h : ℕ) (i : Slot h) : Measurable (debt n h i) := by
  have d := (measurableSet_le (joint n).norm.measurable measurable_const
    (g:=fun _ ↦ (1:ℝ))).inter (pass_open h i).measurableSet
  exact (measurable_const.mul ((measurable_param (n-length h i)).comp
    (measurable_fst.prodMk (joint (length h i)).measurable))).indicator d

public lemma one (i : Slot h) (e : ‖c‖ ≤ 3) (l : depth h ≤ n)
    (v : x ∈ Compare.piece c n h i) :
    debt n h i (c,x) = ((2:ℝ≥0∞)^n)⁻¹ *
      (jac (deriv ((quad c)^[length h i]) x) *
        (fee c (length h i) x * target c n h i ((quad c)^[length h i] x))) := by
  let m := length h i
  have p : 1 < loss h (order h i) * ‖mulAt c x m‖ := v.2.1.2.1
  have k := norm_pos_iff.mp (pos_of_mul_pos_right (one_pos.trans p) (loss_pos ..).le)
  have D : deriv ((quad c)^[m]) x = mulAt c x m := (state c x m).2.deriv
  rw [debt,indicator_of_mem (show (c,x) ∈ {p : P | p.2 ∈ Compare.piece p.1 n h i} from v),
    Compare.target,indicator_of_mem (piece_terminal i e l v)]
  change _ = _ * (jac (deriv ((quad c)^[m]) x) * (fee c m x * _))
  rw [D,← mul_assoc (jac _),Fiber.fee,Compare.cancel k,one_mul]
end Slope
end Tube

end
end MandelbrotArea.Periods.Backward
