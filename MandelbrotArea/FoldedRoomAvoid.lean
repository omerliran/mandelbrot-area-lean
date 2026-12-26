module

public import MandelbrotArea.FoldedRoomBasic

/-!
# The outer test disks avoid the closed folded source
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S T : Layout Idx} {i : Idx} {f : ℂ → ℂ}
  {y : ℂ} {h r : ℝ} {N L : ℕ}

public theorem FoldedEnd.avoid [Fintype Idx] (b₀ : FoldedEnd S T i f h r N L)
    (m : y ∈ closure (filledStrip f (T.island i) h)) (a : ℝ) :
    y ∉ S.strip i '' ball (hline h a) r := by
  rintro ⟨z, hz, rfl⟩
  obtain ⟨c, ε, thin, bound⟩ := b₀.compare
  obtain ⟨w, hw, high, over⟩ := thin.above b₀.cut bound hz
  rcases StripEnd.below thin b₀.cut b₀.strip b₀.into _ m with inside | ⟨u, pos, low, eq⟩
  · exact (T.stripEnd i).misses w (band_thin (half_le_self zero_le_one) hw) (over.symm ▸ inside)
  · have lt := low.trans_lt high
    exact lt.ne (T.same_height i ⟨pos, lt.trans hw.2⟩ hw (eq.trans over.symm))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
