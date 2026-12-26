module

public import MandelbrotArea.VisitWidthBasic
import Mathlib.Tactic.Linarith

/-!
# Cancelling the common period factor in the visit estimates
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {h : ℕ}

public theorem visit_cancel (p W V S : ℝ) (hp : 0 < p)
    (l : p*(301/10000*W-earlyCost h) ≤ S)
    (u : S ≤ V + p*(64*(poolLimit h:ℝ)))
    (b : V ≤ p*(W/50)) : W ≤ visitCeiling h := by
  have bound := (l.trans u).trans (add_le_add b le_rfl)
  rw [← mul_add] at bound
  unfold visitCeiling
  linarith only [le_of_mul_le_mul_left bound hp]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
