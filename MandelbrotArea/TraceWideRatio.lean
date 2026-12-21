module

public import MandelbrotArea.TraceWideBand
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
# Strict control of the change in the parameter direction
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

public theorem ratio (p : 0 < a) (h : Clear c z n a) :
    response c z n / mulAt c z n =
      ∑ i ∈ Finset.range n, (mulAt c z (i+1))⁻¹ := by
  induction n with
  | zero => simp [response_zero]
  | succ n ih =>
    have v : Clear c z n a := fun i l ↦ h _ (by omega)
    have g := norm_pos_iff.mp (Loose.nonzero p h)
    rw [Finset.sum_range_succ,← ih v,response_step,add_div,one_div]
    congr 1
    rw [mulAt_step,point] at g ⊢
    exact mul_div_mul_left _ _ (left_ne_zero_of_mul g)

public theorem response_loss : ∀ᶠ h : ℕ in atTop, ∀ {c z : ℂ} {m : ℕ}, Free c z →
    ‖c‖ ≤ 3 → Confined c z (depth h) → m ≤ depth h →
    Clear c z m ((scale h)^120) →
    ‖response c z m‖ < total h * ‖mulAt c z m‖ := by
  filter_upwards [prefix_loss,eventually_gt_atTop 0] with h v u
  intro c z m s e g l H
  have t := scale_pos h
  have d := Loose.nonzero (pow_pos t _) H
  rw [← div_lt_iff₀ d,← norm_div,ratio (pow_pos t _) H]
  rcases m.eq_zero_or_pos with rfl|k
  · simp only [Finset.range_zero,Finset.sum_empty,norm_zero,total]
    exact mul_pos (Nat.cast_pos.mpr (show 0 < depth h by unfold depth; omega)) (loss_pos ..)
  refine (norm_sum_le ..).trans_lt (lt_of_lt_of_le
    (Finset.sum_lt_sum_of_nonempty (g:=fun _ ↦ loss h 256)
      (Finset.nonempty_range_iff.mpr k.ne') ?_) ?_)
  · intro i y
    have a := Nat.succ_le_of_lt (Finset.mem_range.mp y)
    have w := v s e g (a.trans l) (fun n t ↦ H _ (t.trans_le a))
    have b := pos_of_mul_pos_right (one_pos.trans w) (loss_pos _ _).le
    rwa [norm_inv,inv_lt_iff_one_lt_mul₀ b]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,total]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (loss_pos _ _).le
end Wide
end Tube

end
end MandelbrotArea.Periods.Backward
