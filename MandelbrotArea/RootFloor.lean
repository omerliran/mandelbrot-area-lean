module

public import MandelbrotArea.RootBuffer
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
# A lower bound at every earlier visit

A separating disk containing the critical value deep inside implies a
second disk of radius inverse quadratic in the landing derivative.
The bound survives arbitrary approach to the original disk boundary
as long as the prescribed relative margin is kept.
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

open Rigidity
namespace RootChart
variable (h : RootChart c x n R)
include h

public theorem floor (b : c ∈ ball x (R/1000000000)) (l : i < n) :
    1 ≤ 32 * ‖critical i c‖ * ‖mulAt c x n‖ := by
  obtain ⟨j,t,d⟩ := Finset.exists_min_image (Finset.range n) (fun j ↦ ‖critical j c‖)
    ⟨i,Finset.mem_range.mpr l⟩
  have a : j < n := Finset.mem_range.mp t
  have u := h.prior b a
  have p : 0 < ‖critical j c‖ := by
    rcases (norm_nonneg (critical j c)).eq_or_lt with y|y
    · rw [← y] at u
      linarith only [u,h.pos]
    exact y
  have w := norm_pos_iff.mpr h.regular
  have y := h.enlarge p (fun _ r ↦ d _ (Finset.mem_range.mpr r))
  have m : ‖critical j c‖/(4*‖mulAt c x n‖) ≤ 8 * ‖critical j c‖^2 := by
    rcases le_total (‖critical j c‖/(4*‖mulAt c x n‖)) R with v|v
    · exact v.trans u
    exact y.prior (ball_subset_ball (div_le_div_of_nonneg_right v (by norm_num)) b) a
  rw [div_le_iff₀ (by positivity)] at m
  have f : 1 ≤ 32 * ‖critical j c‖ * ‖mulAt c x n‖ :=
    le_of_mul_le_mul_left (by linarith only [m]) p
  exact f.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (d i (Finset.mem_range.mpr l)) (by norm_num)) w.le)

public lemma improved (b : c ∈ ball x (R/1000000000)) :
    RootChart c x n (1/(128*‖mulAt c x n‖^2)) := by
  have w := norm_pos_iff.mpr h.regular
  have y := h.enlarge (by positivity : 0 < 1/(32*‖mulAt c x n‖)) (by
    intro i l
    rw [div_le_iff₀ (by positivity)]
    linarith only [h.floor b l])
  convert y using 1
  ring

end RootChart

end
end MandelbrotArea.Periods.Renorm.Visits
