module

public import MandelbrotArea.DiskWordBasic

/-!
# Contacts recorded by the physical word
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b y : ℂ} {D : ℂ → Set ℂ} {M N : Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {ω : List C(I,ℂ)}

public theorem PhysicalWord.visits (v : PhysicalWord f p cL α a β b ω) (k : M.Finite) :
    (∃ s ∈ Icc α β, DiskHit M D L s y) ↔ y ∈ sourcesOf ω ∨ y = b := by
  induction v with
  | @nil α β a u =>
    simp only [sourcesOf, List.map_nil, List.toFinset_nil, Finset.notMem_empty, false_or]
    constructor
    · rintro ⟨s,w,t⟩
      exact u.mark k w t
    · rintro rfl
      exact ⟨α,left_mem_Icc.mpr u.le,u.left⟩
  | @cons α β α₁ β₁ a b z ω u g _ rest ih =>
    have head : sourcesOf (g.path cL f p :: ω) = insert a (sourcesOf ω) := by
      simp only [sourcesOf, List.map_cons, List.toFinset_cons, DiskGap.path_zero]
    rw [head,Finset.mem_insert,or_assoc,← ih]
    have l := u.le.trans g.lt.le
    constructor
    · rintro ⟨s,w,t⟩
      rcases le_or_gt s α₁ with i | i
      · exact Or.inl (u.mark k ⟨w.1,i⟩ t)
      rcases le_or_gt β₁ s with j | j
      · exact Or.inr ⟨s,⟨j,w.2⟩,t⟩
      exact (g.clear s ⟨i,j⟩ y t.mark t.point).elim
    · rintro (rfl | ⟨s,w,t⟩)
      · exact ⟨α,left_mem_Icc.mpr (l.trans rest.ends.2.2),u.left⟩
      exact ⟨s,⟨l.trans w.1,w.2⟩,t⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
