module

public import MandelbrotArea.FoldedRoomBasic

/-!
# Enclosing a connected set that misses the boundary strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {f : ℂ → ℂ} {K D : Set ℂ} {w h r : ℝ}

public theorem StripEnd.enclose (d : StripEnd f K w) (h₀ : 0 < h) (l : h < 1/2)
    (r₀ : 0 < r) (c₀ : IsPreconnected D) (a₁ : (D ∩ filledStrip f K h).Nonempty)
    (b₀ : ∀ y ∈ D, ∀ a : ℝ, y ∉ f '' ball (hline h a) r) :
    D ⊆ filledStrip f K h := by
  have op := (d.domain h₀ l).1
  refine c₀.subset_of_closure_inter_subset op a₁ ?_
  rintro y ⟨hy,dy⟩
  by_contra out
  have edge : y ∈ frontier (filledStrip f K h) := by
    rw [op.frontier_eq]
    exact ⟨hy,out⟩
  rw [d.frontier_eq h₀ l] at edge
  obtain ⟨a,ha⟩ := edge
  exact b₀ y dy a ⟨hline h a,mem_ball_self r₀,ha⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
