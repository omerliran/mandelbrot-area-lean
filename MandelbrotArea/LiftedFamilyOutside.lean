module

public import MandelbrotArea.LiftedFamilyBasic

/-!
# Lifted islands cover exactly the points projecting outside the region
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {P : ℂ → ℂ} {Y : Set ℂ} {z : ℂ} {i : Idx}

public theorem Layout.lifted_exterior (l : Y ∈ B.lifted P) :
    MapsTo P Y B.regionᶜ := by
  obtain ⟨i,_,_,rfl⟩ := l
  intro w h e
  exact (B.outside _).mp e i (islandAt_sub _ _ _ h).2

public theorem Layout.lifted_contains (k : z ∈ overIsland P (B.island i)) :
    islandAt P (B.island i) z ∈ B.lifted P :=
  ⟨i,z,k,rfl⟩

public theorem Layout.lifted_iff (B : Layout Idx) (P : ℂ → ℂ) (k : z ∈ disk) :
    (∃ Y ∈ B.lifted P, z ∈ Y) ↔ P z ∉ B.region := by
  constructor
  · rintro ⟨_,l,h⟩
    exact lifted_exterior l h
  intro h
  change P z ∈ B.regionᶜ at h
  rw [B.holes] at h
  obtain ⟨i,r⟩ := mem_iUnion.mp h
  have e : z ∈ overIsland P (B.island i) := ⟨k,r⟩
  exact ⟨_,lifted_contains e,islandAt_self e⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
