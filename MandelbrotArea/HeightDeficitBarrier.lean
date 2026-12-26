module

public import MandelbrotArea.HeightDeficitBasic

/-!
# A shift with vanishing lower height cannot raise a point
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {f : ℂ → ℂ} {p q : ℝ} {z : ℂ}

public theorem LowShift.le (d : LowShift f p q) (a₀ : z ∈ band 1) : (f z).im ≤ z.im := by
  by_contra! e
  have shift : StripShift (fun w ↦ f w - w) 1 p (q-p) := by
    refine ⟨d.shift.pos, fun w h ↦ (d.shift.reg w h).sub analyticAt_id, fun w h ↦ ?_⟩
    rw [d.shift.step w h, Complex.ofReal_sub]
    ring
  let τ := (f z).im - z.im
  have pos : 0 < τ := sub_pos.mpr e
  obtain ⟨s, hs, low⟩ := d.low τ pos
  have strict : (f z - z).im < τ := by
    apply shift.barrier hs (sub_lt_self 1 pos) _ _ z a₀
    · intro w h i
      rw [Complex.sub_im]
      exact (sub_lt_self _ h.1).trans (low (show w ∈ band s from ⟨h.1, i⟩)).2
    · intro w h i
      rw [Complex.sub_im]
      linarith only [i, (d.into h).2]
  rw [Complex.sub_im] at strict
  exact lt_irrefl τ strict

end MandelbrotArea.Periods.Renorm.Coverage.Surface
