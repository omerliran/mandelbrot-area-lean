module

public import MandelbrotArea.RoomScaleBasic
import Mathlib.Tactic.Linarith

/-!
# The height margin throughout the test disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {w h r ε t : ℝ} {N L : ℕ}

public theorem RoomCut.drop (d : RoomCut w h r N L)
    (l : 0 < ε) (u₀ : ε ≤ clearance N/4)
    (v₀ : h-r ≤ t) (u₁ : t ≤ h+r) :
    (1-clearance N)*h < (1-ε)*t ∧ ε+t < 1/2 := by
  have top : t ≤ h + h := u₁.trans (add_le_add le_rfl d.le)
  have loss : ε*t ≤ clearance N/4*(h+h) :=
    (mul_le_mul_of_nonneg_left top l.le).trans
      (mul_le_mul_of_nonneg_right u₀ (add_nonneg d.pos.le d.pos.le))
  constructor
  · linarith only [loss, v₀, d.test, d.radius]
  · linarith only [top, d.low, u₀, clearance_half N]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
