module

public import MandelbrotArea.SignedStopBasic

/-!
# A common starting mark for all records of a passage
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {E : Passage S}
  {a : ℂ} {M Z K : Set ℂ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {C : ℂ → ℂ → ℂ} {s β : ℝ} {F : ∀ b ∈ M, DiskRoof (D b) Z}
  {c₀ : List C(I,ℂ) × Set ℂ}

public theorem Passage.fixed_start (E : Passage S) (f : DiskFrames M D χ)
    (q : S.AtDisks K D) (i : K ⊆ M) :
    ∃ a ∈ K, E.floorSet ⊆ D a ∧ ∀ b ∈ M, ∀ s ∈ E.baseInterval, E.leaf s 0 ∈ D b → b = a := by
  obtain ⟨a, ha, edge⟩ := E.floor_edge q
  have sub := edge.trans (f.chart a (i ha)).compact.isClosed.frontier_subset
  exact ⟨a, ha, sub, fun _ hb s hs hit =>
    f.layer.unique hb (i ha) hit (sub ⟨s, hs, rfl⟩)⟩

public theorem usesRecord.first (u : usesRecord E f F C a c₀ s β) :
    a ∈ M ∧ s ∈ E.baseInterval ∧ E.leaf s 0 ∈ D a := by
  obtain ⟨h, _, arrival, _⟩ := u
  exact ⟨arrival.word.ends.1.mark, Passage.trimmed_base h, arrival.word.ends.1.point⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
