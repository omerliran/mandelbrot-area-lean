module

public import MandelbrotArea.StartIslandBasic

/-!
# The physical side of the hull near a starting island
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {U K Y : Set ℂ} {x : ℂ} {n : ℕ} {i : Idx} {s : ℝ}

public theorem StartIsland.side [Finite Idx] (h : StartIsland E B x n P G F i Y)
    (d : Recovered x n P (E.physical J) G F) (q : PuncturedLayout B U P)
    (r : Pairwise (fun i j => Disjoint (A.island i) (A.island j)))
    (k : IsCompact K) (b : K ⊆ disk)
    (p : ∀ w ∈ K, w ∈ Y → P w ∉ interior (B.island i))
    (l : s ∈ E.baseInterval) :
    ∀ᶠ w in 𝓝 (E.foot G s), w ∈ addedRegion K → w ∈ F ⁻¹' A.region := by
  obtain ⟨a, inside, omitted⟩ := q.omitted i
  have foot := h.feet l
  have eq := q.through h.lifted foot (h.over d.sheet foot)
  rw [eq] at p foot
  exact d.sheet.added_side q.proj q.domain (B.closedChart i) inside omitted
    k b p r foot (h.back (h.feet l)) h.maps

end MandelbrotArea.Periods.Renorm.Coverage.Surface
