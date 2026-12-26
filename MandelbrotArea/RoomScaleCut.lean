module

public import MandelbrotArea.RoomScaleBasic
import Mathlib.Tactic.Linarith

/-!
# Converting the uniform scale to the actual strip width
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {B s w : ℝ} {N L : ℕ}

public theorem RoomScale.cut (d : RoomScale B s N L) (p : 0 < w) (b : w ≤ B) :
    RoomCut w (s*w) (clearance N/4*(s*w)) N L := by
  refine ⟨mul_pos d.pos p, (mul_le_mul_of_nonneg_left b d.pos.le).trans d.height,
    ?_, ?_, rfl, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right d.small p.le, p]
  · linarith only [mul_le_mul_of_nonneg_right d.steps p.le]
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right d.chain p.le

public theorem RoomScale.inner (d : RoomScale B s N L) : 3 ≤ L*(s/2) := by
  refine d.chain.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg L))
  linarith only [mul_le_mul_of_nonneg_right (clearance_half N) d.pos.le, d.pos]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
