module

public import MandelbrotArea.DoubleReturnBasic

/-!
# The lower fibers of the lifted return have double period
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m : ℕ} {x z y : ℂ} {h : ℝ} {S : Layout (Fin (m+1))} {K : Set ℂ}
  {H g : ℂ → ℂ}

public theorem ReturnStrip.fibers (d : ReturnStrip S x K h H g) (c₀ : ∃ Q, ClosedChart Q K)
    (a₀ : z ∈ band (1/2)) (b₀ : y ∈ band (1/2)) :
    g z = g y ↔ ∃ j : ℤ, z = y + (j:ℂ)*((2*S.width 0:ℝ):ℂ) := by
  have hy : y ∈ band 1 := band_thin (half_le_self zero_le_one) b₀
  constructor
  · intro e
    obtain ⟨n, turn⟩ := d.turns a₀ b₀ e
    rcases Int.even_or_odd n with ⟨j, hn⟩ | ⟨j, hn⟩
    · refine ⟨j, ?_⟩
      rw [turn, hn]
      push_cast
      ring
    · have step : z = y + S.width 0 + (j:ℂ)*((2*S.width 0:ℝ):ℂ) := by
        rw [turn, hn]
        push_cast
        ring
      have shifted := (band_shift _ (S.width 0) _).mpr hy
      rw [step, d.period c₀ shifted, d.switch c₀ _ hy] at e
      exact (d.nonzero hy (neg_eq_self.mp e)).elim
  · rintro ⟨j, rfl⟩
    exact d.period c₀ hy j

end MandelbrotArea.Periods.Renorm.Coverage.Surface
