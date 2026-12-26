module

public import MandelbrotArea.FoldedRoomBasic

/-!
# Separating an intermediate filled strip from the base pool
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S T : Layout Idx} {i : Idx} {f : ℂ → ℂ}
  {p h r ε : ℝ} {N L : ℕ} {c : Idx → ℝ}

public theorem ThinEnds.intermediate [Fintype Idx] {j₀ : Idx}
    (a₀ : ThinEnds S T c ε) (d : RoomCut (S.width i) h r N L)
    (b₀ : ε ≤ clearance N/4) (e₀ : j₀ ≠ i)
    (a₁ : Pairwise (fun i j => Disjoint (T.island i) (T.island j)))
    (b₁ : Approaches f (T.island j₀))
    (l₀ : AnalyticOnNhd ℂ f (band 1)) (u₀ : MapsTo f (band 1) T.region)
    (l : 0 < p) (v₀ : ∀ z ∈ band 1, f (z+p) = f z) :
    Disjoint (filledStrip f (T.island j₀) h) (S.pool i h) := by
  have low : h ≤ 1 := (d.half.trans (half_lt_self one_pos)).le
  have sub : filledStrip f (T.island j₀) h ⊆ T.pool j₀ h :=
    union_subset (T.island_pool j₀ h) (b₁.in_pool l₀ u₀ l v₀ low).image_subset
  have inc : h ≤ h+ε := le_add_of_nonneg_right ((a₀.pos i).trans_le (a₀.le i)).le
  exact (T.pool_disjoint a₁ (d.fit b₀) e₀).mono
    (sub.trans (T.pool_mono j₀ inc)) (a₀.pool i d.pos low)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
