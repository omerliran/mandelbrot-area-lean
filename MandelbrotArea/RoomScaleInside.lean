module

public import MandelbrotArea.RoomScaleBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inner clearance at doubled period and room for the height error
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {f : ℂ → ℂ} {K : Set ℂ} {y : ℂ} {B s w h r ε : ℝ} {N L : ℕ}

public theorem RoomScale.inside (d : RoomScale B s N L) (p : 0 < w) (b : w ≤ B)
    (l : 3 ≤ L*(s/2)) (g : StripEnd f K (2*w)) (k₀ : y ∈ K) :
    ball y (clearance L * Metric.diam K) ⊆ filledStrip f K (s*w) := by
  have ht : s*w ∈ Ioc (0:ℝ) (1/10) :=
    ⟨mul_pos d.pos p, (mul_le_mul_of_nonneg_left b d.pos.le).trans d.height⟩
  have eq : s/2*(2*w) = s*w := by ring
  rw [← eq]
  refine g.clearance_at ?_ (by linarith [d.small]) ?_ l k₀
  · exact (mul_pos_iff_of_pos_right g.pos).mp (eq.symm ▸ ht.1)
  · rw [eq]
    linarith [ht.2]

public theorem RoomCut.fit (d : RoomCut w h r N L) (u : ε ≤ clearance N/4) :
    h+ε ≤ 1/2 := by
  linarith [d.low, clearance_half N]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
