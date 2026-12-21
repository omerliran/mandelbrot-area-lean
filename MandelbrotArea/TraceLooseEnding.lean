module

public import MandelbrotArea.TraceLooseExcursion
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
# Cancellation at successive visits by a last-visit induction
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
namespace Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {T : ℕ}

public lemma prior (v : ¬ Clear c z n r) :
    ∃ i < n, ‖(quad c)^[i] z‖ < r ∧ ∀ j, i < j → j < n → r ≤ ‖(quad c)^[j] z‖ := by
  let P (j : ℕ) := j < n ∧ ‖(quad c)^[j] z‖ < r
  unfold Clear at v
  push Not at v
  obtain ⟨j,y,t⟩ := v
  obtain ⟨h,u⟩ := Nat.findGreatest_spec (P:=P) y.le ⟨y,t⟩
  refine ⟨_,h,u,fun k a b ↦ le_of_not_gt fun w ↦ ?_⟩
  exact a.not_ge (Nat.le_findGreatest b.le ⟨b,w⟩)

public lemma restore (s : Free c z) (e : ‖c‖ ≤ 3) (H : Wait L r T)
    (v : ‖(quad c)^[n] z‖ ≤ r) (u : i < n) (b : ‖(quad c)^[i] z‖ < r)
    (q : ∀ j, i < j → j < n → r ≤ ‖(quad c)^[j] z‖) :
    ‖(quad c)^[i] z‖ ≤ L^(n-i) * r * ‖mulAt c ((quad c)^[i] z) (n-i)‖ := by
  refine excursion H (s.shift i) e b.le ?_ (Nat.sub_pos_of_lt u) ?_
  · rw [← iterate_add_apply,Nat.sub_add_cancel u.le]
    exact v
  intro j a l
  rw [← iterate_add_apply]
  exact q _ (by omega) (by omega)

/-- The end factor from the preceding prefix cancels exactly
against the start factor of the excursion just removed. -/
public theorem ending (H : Wait L δ T) (d : δ ≤ 1) (s : Free c z) (e : ‖c‖ ≤ 3)
    (g : ‖z‖ ≤ 3) (a : 0 < b) (v : b ≤ δ) (u : Clear c z n b)
    (t : ‖(quad c)^[n] z‖ ≤ δ) :
    b^2 ≤ 12 * L^n * ‖mulAt c z n‖ * max b ‖(quad c)^[n] z‖ := by
  have P := zero_lt_one.trans H.base
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl|l
    · have B := v.trans d
      simp only [pow_zero,iterate_zero_apply,mulAt,orbit,norm_one]
      linarith only [pow_le_of_le_one a.le B (show 2 ≠ 0 by decide),a,le_max_left b ‖z‖]
    let r := max b ‖(quad c)^[n] z‖
    have p := a.trans_le (le_max_left b ‖(quad c)^[n] z‖)
    have h := H.smaller p (max_le v t)
    have k := le_max_right b ‖(quad c)^[n] z‖
    by_cases w : Clear c z n r
    · have Y := arrival h s e w k g l
      rw [pow_two]
      exact mul_le_mul ((le_max_left ..).trans Y) (le_max_left ..) a.le
        (p.le.trans Y)
    obtain ⟨i,f,B,U⟩ := prior w
    have R := restore s e h k f B U
    have A := ih i f (fun j y ↦ u j (y.trans f)) (B.le.trans (max_le v t))
    rw [max_eq_right (u i f)] at A
    have Z := A.trans (mul_le_mul_of_nonneg_left R (by positivity))
    refine Z.trans_eq ?_
    rw [show n = i + (n-i) from (Nat.add_sub_of_le f.le).symm] at *
    simp only [Nat.add_sub_cancel_left,chain,pow_add]
    ring
end Loose
end Tube

end
end MandelbrotArea.Periods.Backward
