module

public import MandelbrotArea.TraceTubeMotion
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
# Uniform derivative losses with the improved bound at the endpoint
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

@[expose] public def loss (h j : ℕ) : ℝ := budget (depth h)/(scale h)^j
@[expose] public def total (h : ℕ) : ℝ := depth h * loss h 256

public lemma loss_pos (h j : ℕ) : 0 < loss h j :=
  div_pos (budget_pos _) (pow_pos (scale_pos _) _)

public lemma total_nonneg (h : ℕ) : 0 ≤ total h :=
  mul_nonneg (Nat.cast_nonneg _) (loss_pos h _).le

public lemma all_cost (s : NoShort c (depth h)) (e : Confined c z (depth h))
    (u : m ≤ depth h) (H : Clear c z m ((scale h)^128)) :
    1 ≤ loss h 256 * ‖mulAt c z m‖ := by
  rw [loss,div_mul_eq_mul_div,one_le_div (pow_pos (scale_pos _) _)]
  have b := before (s.weaken u) (e.shorten u) (pow_pos (scale_pos _) _)
    (pow_le_one₀ (scale_pos _).le (scale_le _)) H
  rw [← pow_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_right (budget_mono u) (norm_nonneg _))

public lemma hit_cost (s : NoShort c (depth h)) (e : Confined c z (depth h))
    (u : m ≤ depth h) (H : Clear c z m ((scale h)^j))
    (g : ‖(quad c)^[m] z‖ ≤ (scale h)^(j+1)) :
    1 ≤ loss h j * ‖mulAt c z m‖ := by
  rw [loss,div_mul_eq_mul_div,one_le_div (pow_pos (scale_pos _) _)]
  rcases m.eq_zero_or_pos with rfl|l
  · simpa [mulAt,orbit] using
      (pow_le_one₀ (n:=j) (scale_pos h).le (scale_le h)).trans (budget_one (depth h))
  have a := hit (s.weaken u) (e.shorten u) (pow_pos (scale_pos _) _) H l
    (g.trans (pow_le_pow_of_le_one (scale_pos h).le (scale_le h) (Nat.le_succ _)))
  exact a.trans (mul_le_mul_of_nonneg_right (budget_mono u) (norm_nonneg _))

public theorem ratio_bound (s : NoShort c (depth h)) (e : Confined c z (depth h))
    (u : m ≤ depth h) (H : Clear c z m ((scale h)^128)) :
    ‖response c z m / mulAt c z m‖ ≤ total h := by
  rw [response_ratio (s.weaken u) (e.shorten u) (pow_pos (scale_pos _) _)
      (pow_le_one₀ (scale_pos _).le (scale_le _)) H]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum
    (g:=fun _ ↦ loss h 256) ?_).trans ?_)
  · intro i l
    have a := Nat.succ_le_of_lt (Finset.mem_range.mp l)
    have w := all_cost s e (a.trans u) (fun n v ↦ H _ (v.trans_le a))
    have b := pos_of_mul_pos_right (one_pos.trans_le w) (loss_pos _ _).le
    rwa [norm_inv,inv_le_iff_one_le_mul₀ b]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,total]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast u) (loss_pos _ _).le
end Tube

end
end MandelbrotArea.Periods.Backward
