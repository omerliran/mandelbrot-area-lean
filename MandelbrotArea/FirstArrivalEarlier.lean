module

public import MandelbrotArea.FirstArrivalBasic

/-!
# The marks reached strictly before a first arrival
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b y : ℂ} {D : ℂ → Set ℂ} {M N : Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {ω : List C(I,ℂ)}

public theorem Arrival.earlier (h : Arrival f p cL α a β b ω) (k : M.Finite) :
    (∃ s ∈ Ico α β, DiskHit M D L s y) ↔ y ∈ sourcesOf ω := by
  constructor
  · rintro ⟨s,q,t⟩
    exact h.before s q y t
  intro v
  obtain ⟨s,q,t⟩ := (h.word.visits k).mpr (Or.inl v)
  refine ⟨s,⟨q.1,lt_of_le_of_ne q.2 ?_⟩,t⟩
  rintro rfl
  have e := t.unique (f.layer.mono p) h.word.ends.2.1
  exact h.fresh (e ▸ v)

public theorem Arrival.card (h : Arrival f p cL α a β b ω) :
    (reachedMarks ω b).card = (sourcesOf ω).card + 1 :=
  Finset.card_insert_of_notMem h.fresh

end MandelbrotArea.Periods.Renorm.Coverage.Surface
