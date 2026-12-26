module

public import MandelbrotArea.HeightDeficitBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Harnack comparison for a nonnegative real part on the disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {f : ℂ → ℂ} {e : ℂ}

public theorem nonneg_harnack (a₀ : AnalyticOnNhd ℂ f (ball 0 1))
    (b₀ : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ (f z).re) (l : ‖e‖ ≤ 1/3) :
    (f e).re ≤ 4*(f 0).re := by
  have inside : ‖e‖ < 1 := l.trans_lt (by norm_num)
  have center := b₀ 0 (mem_ball_self one_pos)
  have point := b₀ e (mem_ball_zero_iff.mpr inside)
  apply le_of_forall_pos_le_add
  intro ε pos
  have reg : AnalyticOnNhd ℂ (fun z => f z + (ε:ℂ)) (ball 0 1) :=
    fun z hz => (a₀ z hz).add analyticAt_const
  have strict : ∀ z ∈ ball (0:ℂ) 1, 0 < (f z + (ε:ℂ)).re := by
    intro z hz
    rw [Complex.add_re, Complex.ofReal_re]
    exact add_pos_of_nonneg_of_pos (b₀ z hz) pos
  have bound := (MandelbrotArea.Periods.Perturbation.positive_real reg strict inside).1
  simp only [Complex.add_re, Complex.ofReal_re] at bound
  have scale := mul_le_mul_of_nonneg_right l
    (add_nonneg (add_nonneg point pos.le) (add_nonneg center pos.le))
  linarith only [bound, scale, center]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
