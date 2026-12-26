module

public import MandelbrotArea.FoldedRoomBasic
import Mathlib.Tactic.Linarith

/-!
# Clearance from the outer level of a filled strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {f : ℂ → ℂ} {K D : Set ℂ} {y : ℂ} {h r w : ℝ} {N L : ℕ}

public theorem RoomCut.gap (d : RoomCut w h r N L)
    (e₀ : StripEnd f K w) (a₀ : D ⊆ K)
    (m : y ∈ filledStrip f K h)
    (b₀ : ∀ a : ℝ, y ∉ f '' Metric.ball (hline h a) r) :
    Metric.ball y (clearance L * Metric.diam D) ⊆ filledStrip f K h := by
  have narrow : 2*r ≤ w := (mul_le_mul_of_nonneg_left d.le zero_le_two).trans d.narrow
  have low : h+r ≤ 1/2 := by linarith only [d.low, d.le]
  exact e₀.ball_subset d.radius narrow d.le low d.chain m (a₀.trans subset_union_left) b₀

end MandelbrotArea.Periods.Renorm.Coverage.Surface
