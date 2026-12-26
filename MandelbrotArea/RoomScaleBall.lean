module

public import MandelbrotArea.RoomScaleBasic
import Mathlib.Tactic.Linarith

/-!
# Height control on test disks and clearance for the filled strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {f : ℂ → ℂ} {K : Set ℂ} {y z : ℂ} {w h r a : ℝ} {N L : ℕ}

public theorem RoomCut.ball (d : RoomCut w h r N L) (b : z ∈ ball (hline h a) r) :
    z ∈ band 1 ∧ h-r ≤ z.im ∧ z.im ≤ h+r := by
  rw [mem_ball, dist_eq_norm] at b
  have e := (Complex.abs_im_le_norm _).trans_lt b
  rw [Complex.sub_im, hline_im, abs_lt] at e
  exact ⟨⟨by linarith only [d.le, e.1], by linarith only [d.le, d.half, e.2]⟩,
    by linarith only [e.1], by linarith only [e.2]⟩

public theorem RoomCut.core (d : RoomCut w h r N L) (g : StripEnd f K w)
    (k₀ : y ∈ K) :
    Metric.ball y (clearance L * Metric.diam (filledStrip f K h)) ⊆ filledStrip f K h := by
  have low : h+h ≤ 1/2 := by linarith only [d.low]
  have chain : 3*w ≤ L*h :=
    d.chain.trans (mul_le_mul_of_nonneg_left d.le (Nat.cast_nonneg _))
  apply g.ball_subset d.pos d.narrow le_rfl low chain (.inl k₀) (Subset.refl _)
  rintro a ⟨z, b, rfl⟩
  have band₀ := StripEnd.ball_low (z := hline h a) (r := h)
    (by rw [hline_im]) (by rwa [hline_im])
  exact g.misses z (band_thin (half_lt_self one_pos).le (band₀ b)) k₀

end MandelbrotArea.Periods.Renorm.Coverage.Surface
