module

public import MandelbrotArea.TraceCompareDebit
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
# Active stopping classes and terminal caps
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

@[expose] public def piece (c : ℂ) (n h : ℕ) (i : Slot h) := {x : ℂ |
  ‖(quad c)^[n] x‖ ≤ 1 ∧ (c,x) ∈ Pass h i}

public lemma piece_borel (c : ℂ) (n h : ℕ) (i : Slot h) :
    MeasurableSet (piece c n h i) :=
  (measurableSet_le ((joint n).comp (continuous_const.prodMk continuous_id)).norm.measurable
    measurable_const).inter ((pass_open h i).preimage
      (continuous_const.prodMk continuous_id)).measurableSet

public lemma piece_terminal (i : Slot h) (e : ‖c‖ ≤ 3) (l : depth h ≤ n)
    (v : x ∈ piece c n h i) :
    (quad c)^[length h i] x ∈ closedBall 0 (cap h i) := by
  apply mem_closedBall_zero_iff.mpr
  rcases v.2.1.2.2.2 with rfl|d
  · exact confined e l v.1 _ le_rfl
  exact d.le

@[expose] public def target (c : ℂ) (n h : ℕ) (i : Slot h) :=
  (closedBall (0:ℂ) (cap h i)).indicator (param (n-length h i) c)

public lemma target_borel (c : ℂ) (n h : ℕ) (i : Slot h) :
    Measurable (target c n h i) :=
  ((measurable_param _).comp
    (measurable_const.prodMk measurable_id)).indicator measurableSet_closedBall

public lemma piece_point (i : Slot h) (e : ‖c‖ ≤ 3) (l : depth h ≤ n)
    (v : x ∈ piece c n h i) :
    residual n h (c,x) ≤ ((2:ℝ≥0∞)^n)⁻¹ *
      (jac (deriv ((quad c)^[length h i]) x) *
        (fee c (length h i) x * target c n h i ((quad c)^[length h i] x))) := by
  let m := length h i
  have p : 1 < loss h (order h i) * ‖mulAt c x m‖ := v.2.1.2.1
  have k := norm_pos_iff.mp (pos_of_mul_pos_right (one_pos.trans p) (loss_pos ..).le)
  have D : deriv ((quad c)^[m]) x = mulAt c x m := (state c x m).2.deriv
  rw [target,indicator_of_mem (piece_terminal i e l v)]
  change _ ≤ _ * (jac (deriv ((quad c)^[m]) x) * (fee c m x * _))
  rw [D,← mul_assoc (jac _),Fiber.fee,cancel k,one_mul]
  exact transfer ((shorter h i).trans l) v.1 v.2.1.2.2.1
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
