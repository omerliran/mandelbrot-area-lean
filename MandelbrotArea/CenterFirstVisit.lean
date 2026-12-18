module

public import MandelbrotArea.CenterSecond
public import MandelbrotArea.CriticalJump
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Excluding a contraction through a first separated visit

The disk argument only requires the absence of the attracting
period in question. It applies at all earlier visits of a center.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

public theorem separated_visit (s : c ∉ test (i+1)) (p : 0 < R)
    (w : ∀ k < i, R ≤ dist (critical k c) (critical i c)) :
    R ≤ 4*(‖critical i c‖+R)^2 * ‖dyn c i‖ := by
  obtain ⟨g,t⟩ := Clear.lift p (fun k m ↦ by rw [← dist_eq_norm]; exact w k m)
  have l := congrArg norm t.slope
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le] at l
  by_contra! d
  have b : (‖critical i c‖+R)^2 < ‖deriv g 0‖/4 := by
    apply lt_of_mul_lt_mul_right _ (norm_nonneg (dyn c i))
    linarith only [l,d]
  apply s (disk_attracts (z:=c) (by positivity : 0 < (‖critical i c‖+R)^2) b ?_)
  intro x m
  have k := koebe_quarter t.ana t.injective
  rw [t.mark] at k
  obtain ⟨z,h,rfl⟩ := k m
  have u : ‖(quad c)^[i] (g z)‖ ≤ ‖critical i c‖ + R := by
    rw [t.solves _ h,Clear.target]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact add_le_add_right (mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp h)).le _
  rw [mem_closedBall,dist_eq_norm,iterate_succ_apply',quad,add_sub_cancel_right,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) u 2

public lemma first_visit (s : c ∉ test (i+1)) (p : 0 < ‖critical i c‖)
    (w : ∀ k < i, 2*‖critical i c‖ ≤ ‖critical k c‖) :
    1 ≤ 8*‖dyn c (i+1)‖ := by
  have d := separated_visit s p (by
    intro k h
    rw [dist_eq_norm]
    linarith only [norm_sub_norm_le (critical k c) (critical i c),w k h])
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  exact le_of_mul_le_mul_left (by linarith only [d]) p

public lemma FirstHit.first_distance (h : FirstHit c n) (s : NoShort c n) (v : i < j)
    (u : j < n) (w : ∀ k < i, 2*‖critical i c‖ ≤ ‖critical k c‖) :
    1 ≤ 1024 * ‖dyn c n‖^2 * dist (critical (i+1) c) (critical (j+1) c) := by
  have y := first_visit (s _ (v.trans u)) (norm_pos_iff.mpr (h.earlier _ (v.trans u))) w
  have a := h.inner.earlier (Nat.succ_lt_succ v) u
  have d := norm_pos_iff.mpr h.regular
  rw [orbitRadius,← mul_div_assoc,div_le_iff₀ d] at a
  field_simp at a
  change 1 ≤ 8 * ‖dyn c i.succ‖ at y
  linarith only [a,y]

end
end MandelbrotArea.Periods.Renorm.Visits
