module

public import MandelbrotArea.MoveHitBasic

/-!
# Deck transformations carry lifted islands onto lifted islands
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {P Q : ℂ → ℂ} {U Y : Set ℂ} {x : ℂ}

private theorem Deck.maps_over (d : Deck P Q) : MapsTo Q (overIsland P U) (overIsland P U) := by
  intro z h
  refine ⟨d.map.bij.mapsTo h.1, ?_⟩
  rw [mem_preimage, d.over z h.1]
  exact h.2

private theorem Deck.maps_component (d : Deck P Q) :
    MapsTo Q (islandAt P U x) (islandAt P U (Q x)) := by
  intro y h
  have path : JoinedIn (overIsland P U) x y := h
  exact (path.map (d.map.analytic.continuousOn.mono inter_subset_left)).mono
    d.maps_over.image_subset

public theorem Deck.lifted_image (d : Deck P Q) (k : Y ∈ B.lifted P) :
    Q '' Y ∈ B.lifted P := by
  obtain ⟨i, z, hz, rfl⟩ := k
  refine ⟨i, Q z, d.maps_over hz, Subset.antisymm d.maps_component.image_subset ?_⟩
  intro w hw
  have back := d.inverse.maps_component hw
  rw [d.map.bij.invOn_invFunOn.1 hz.1] at back
  exact ⟨_, back, d.map.bij.invOn_invFunOn.2 (islandAt_sub _ _ _ hw).1⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
