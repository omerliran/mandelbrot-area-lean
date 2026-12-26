module

public import MandelbrotArea.LaneRoofBasic

/-!
# First arrivals on verticals avoiding the exceptional tips
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {E : Passage S}
  {a b : ℂ} {M N Z : Set ℂ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {s β : ℝ} {ω : List C(I,ℂ)} {F : ∀ b ∈ M, DiskRoof (D b) Z}

public theorem roofExceptions_finite (F : ∀ b ∈ M, DiskRoof (D b) Z)
    (k : M.Finite) (t : Z.Finite) : (roofExceptions F).Finite :=
  t.union (k.biUnion' fun b h => (F b h).finite)

public theorem Arrival.good_tip (h : s ∈ E.trimmed (roofExceptions F))
    (u : Arrival f p (Passage.leaf_cont (Passage.trimmed_base h)) 0 a β b ω) :
    (F b u.word.ends.2.1.mark).good (E.leaf s β) := by
  refine ⟨u.edge, fun v => h.2 β u.word.ends.2.1.time (.inr ?_)⟩
  exact mem_iUnion₂.mpr ⟨b,u.word.ends.2.1.mark,v⟩

public theorem Arrival.path_off (h : s ∈ E.trimmed (roofExceptions F))
    (u : Arrival f p (Passage.leaf_cont (Passage.trimmed_base h)) 0 a β b ω) :
    Disjoint (range u.path) Z := by
  rw [u.path_range]
  apply disjoint_left.mpr
  rintro _ ⟨t,i,rfl⟩ j
  exact h.2 t ⟨i.1,i.2.trans u.word.ends.2.1.time.2⟩ (.inl j)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
