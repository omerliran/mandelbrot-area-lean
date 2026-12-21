module

public import MandelbrotArea.TraceFiberFull
public import MandelbrotArea.TraceDirectionalExterior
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
# Multiplicities before and after the final stop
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

/-- The last class pays for all inverse branches by packing.
Earlier classes pay the full degree, offset by a small terminal disk. -/
@[expose] public def label (h : ℕ) (i : Slot h) : ℝ :=
  if i = none then 16 * (price h)^2
  else (2:ℝ)^(length h i) * (loss h (order h i))^2

public lemma label_nonneg (h : ℕ) (i : Slot h) : 0 ≤ label h i := by
  unfold label
  split <;> positivity

public theorem allowance (i : Slot h)
    (H : ∀ x ∈ S, ‖x‖ ≤ 3 ∧ (c,x) ∈ Pass h i) :
    Bound ((quad c)^[length h i]) S (fee c (length h i)) (ENNReal.ofReal (label h i)) := by
  by_cases v : i = none
  · subst i
    rw [label,ite_eq_left rfl]
    exact survivor H
  let m := length h i
  let L := loss h (order h i)
  intro w I V
  have T : I.card ≤ 2^m := in_phase c m w I fun x p ↦ ⟨mem_univ _,(V _ p).2⟩
  have X (x : ℂ) (k : x ∈ I) : fee c m x ≤ ENNReal.ofReal (L^2) := by
    have t : 1 < L*‖mulAt c x m‖ := (H x (V x k).1).2.1.2.1
    have p : 0 < ‖mulAt c x m‖ :=
      pos_of_mul_pos_right (one_pos.trans t) (loss_pos ..).le
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (by positivity) ((inv_le_iff_one_le_mul₀ p).mpr t.le) 2)
  refine le_trans (Finset.sum_le_sum X) ?_
  rw [Finset.sum_const,nsmul_eq_mul,label,ite_eq_right v,ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_natCast]
  change ENNReal.ofReal (I.card:ℝ) ≤ ENNReal.ofReal ((2:ℝ)^m)
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast T)
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
