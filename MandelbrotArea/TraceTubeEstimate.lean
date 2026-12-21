module

public import MandelbrotArea.TraceTubePrice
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
# An exponentially small bound for arbitrary parameter-dependent tubes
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

@[expose] public def envelope (h : ℕ) : ℝ :=
  ((depth h:ℝ)*128+1)*(36*(depth h:ℝ)^2+18)*budget (depth h)^2*scale h^2

public lemma envelope_pos (h : ℕ) : 0 < envelope h := by
  have := budget_pos (depth h)
  have := scale_pos h
  unfold envelope
  positivity

public lemma slots (h : ℕ) : Fintype.card (Slot h) = depth h * 128 + 1 := by
  simp [Slot]

public lemma normalize (h n : ℕ) :
    (∑ _ : Slot h, ENNReal.ofReal (cost n h) * NNReal.pi ^ 2) =
      (2:ℝ≥0∞)^n * ENNReal.ofReal (envelope h) * NNReal.pi ^ 2 := by
  have U : (Fintype.card (Slot h):ℝ)*cost n h = 2^n * envelope h := by
    rw [slots,envelope,cost]
    push_cast
    ring
  have Q := congrArg ENNReal.ofReal U
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_natCast] at Q
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,Q]

/-- A uniform bound on the horizontal part of a finite critical
pullback. The disk center can depend arbitrarily on the parameter. -/
public theorem tube (u : 0 < h) (s : ∀ c ∈ S, NoShort c (depth h))
    (e : ∀ c ∈ S, ‖c‖ ≤ 3) (l : depth h ≤ n) (Z : ℂ → ℂ) :
    (∫⁻ c in S, ∫⁻ z in ball (Z c) (radius h), param n c z) ≤
      (2:ℝ≥0∞)^n * ENNReal.ofReal (envelope h) * NNReal.pi ^ 2 := by
  have k : S ⊆ closedBall (0:ℂ) 3 := fun c m ↦ mem_closedBall_zero_iff.mpr (e c m)
  have V : Measurable (fun c ↦ ∑ i : Slot h, major n h i c) :=
    Finset.measurable_fun_sum _ (fun i _ ↦ measurable_major n h i)
  refine (setLIntegral_mono V (fun c m ↦ local_bound u (s c m) (e c m) l (Z c))).trans
    ((lintegral_mono_set k).trans ?_)
  rw [lintegral_finsetSum _ (f:=major n h) (fun i _ ↦ measurable_major n h i),
    ← normalize]
  exact Finset.sum_le_sum fun i _ ↦ label_bound l i
end Tube

end
end MandelbrotArea.Periods.Backward
