module

public import MandelbrotArea.LateSlope
public import MandelbrotArea.ReverseGrowth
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
# Two slopes of the inverse at a period doubling

If one inverse contains both the critical value and its halfway
image deep inside it, the return scale is bounded by an absolute
constant. No derivative estimates in parameter space are used here.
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

public lemma double_growth (h : Pullback c 0 j R g) (m : z ∈ disk) (a : g z = c)
    (b : g 0 = critical (j+1) c) (d : 0 < ‖critical j c‖)
    (l : 64 * ‖critical j c‖ ≤ R) :
    20*‖critical j c‖ * ‖mulAt c (critical (j+1) c) j‖ ≤ 21 ∧
    20*‖critical j c‖ * ‖dyn c j‖ ≤ 21 := by
  have p := h.pos
  have t := h.solves _ m
  rw [a,← critical_eq,zero_add] at t
  have e := congrArg norm t
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le] at e
  have q : ‖z‖ ≤ 1/64 := le_of_mul_le_mul_left (by linarith only [e,l]) p
  have r : ‖z‖ < 1 := by linarith
  have u := Univalent.growth h.ana h.inj r
  have v := (Univalent.recentered h.ana h.inj r).1
  rw [← dist_eq_norm,a,b,return_offset,le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr r))] at u
  rw [← dist_eq_norm,a,b,dist_comm,return_offset] at v
  have x : 20*‖critical j c‖^2 ≤ 21*‖deriv g 0‖*‖z‖ := by
    have k : 20 ≤ 21*(1-‖z‖)^2 := by nlinarith
    linarith only [u,mul_le_mul_of_nonneg_left k (sq_nonneg ‖critical j c‖)]
  have y : 20*‖critical j c‖^2 ≤ 21*‖deriv g z‖*‖z‖ := by
    have k : 40 ≤ 41*(1-‖z‖) := by linarith
    have f : 41*(1+‖z‖) ≤ 42 := by linarith
    linarith only [v,mul_le_mul_of_nonneg_left k (sq_nonneg ‖critical j c‖),
      mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ ‖deriv g z‖ * ‖z‖)]
  have w (A B : ℝ) (t : 0 ≤ A) (o' : A*B = R)
      (k : 20*‖critical j c‖^2 ≤ 21*B*‖z‖) : 20*‖critical j c‖*A ≤ 21 := by
    apply le_of_mul_le_mul_right _ d
    linarith only [e,mul_le_mul_of_nonneg_left k t,congrArg (· * ‖z‖) o']
  have f := h.slope Charts.center_mem
  have o := h.slope m
  rw [b] at f
  rw [a] at o
  exact ⟨w _ _ (norm_nonneg _) f x,w _ _ (norm_nonneg _) o y⟩

end
end MandelbrotArea.Periods.Renorm.Visits
