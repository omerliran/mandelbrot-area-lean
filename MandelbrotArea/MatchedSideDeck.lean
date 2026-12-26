module

public import MandelbrotArea.MatchedSideBasic

/-!
# Changing the source of a lifted inclusion

The two lifts have the same image. Lift the second basepoint back
through the first map and use transitivity on the source fiber.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx : Type} {B D : Layout Idx} {g F G : ℂ → ℂ}

public theorem Raises.predeck (a : Raises D.proj B.proj disk F) (d : ClosedDeck B.proj g) :
    Raises D.proj B.proj disk (F ∘ g) :=
  ⟨a.analytic.comp d.map.analytic d.map.bij.mapsTo,a.into.comp d.map.bij.mapsTo,
    fun z i => (a.over _ (d.map.bij.mapsTo i)).trans (d.over z i)⟩

public theorem NestedEnds.change_source [Fintype Idx] (h : NestedEnds B D)
    (a : Raises D.proj B.proj disk F) (b : Raises D.proj B.proj disk G) :
    ∃ g : ℂ → ℂ, ClosedDeck B.proj g ∧ EqOn (F ∘ g) G disk := by
  obtain ⟨x,m,e⟩ := h.surj a ((h.bij b).mapsTo center_disk)
  have eq : B.proj x = B.proj 0 := by
    rw [← a.over _ m,e,b.over _ center_disk]
  obtain ⟨g,d,v⟩ := B.cover.closed_transitive B.domain center_disk m eq
  exact ⟨g,d,(a.predeck d).unique b D.cover D.domain open_disk
    disk_simple.isPathConnected.isConnected.isPreconnected center_disk ((congrArg F v).trans e)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
