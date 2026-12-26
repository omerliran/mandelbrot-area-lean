module

public import MandelbrotArea.TipCutBasic

/-!
# Uniform room for moving the cuts

One tube gives a positive common cut. A second tube allows arbitrary
cut heights near either end of the homotopy.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {W : Set (I × I)}

public theorem tip_tube (w : IsOpen W) (a : ∀ u, (u,0) ∈ W)
    (b : ∀ s, (0,s) ∈ W) (c : ∀ s, (1,s) ∈ W) :
    ∃ s : I, 0 < s ∧ (∀ u, (u,s) ∈ W) ∧
      ∃ N : Set I, IsOpen N ∧ (0:I) ∈ N ∧ (1:I) ∈ N ∧ ∀ u ∈ N, ∀ t, (u,t) ∈ W := by
  have base : (univ : Set I) ×ˢ {(0:I)} ⊆ W := by
    rintro ⟨u,s⟩ ⟨_,h⟩
    change s = 0 at h
    subst s
    exact a u
  obtain ⟨U,V,_,o,l,r,k⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton w base
  obtain ⟨t,p,m⟩ := exists_Ico_subset_of_mem_nhds
    (o.mem_nhds (r (mem_singleton _))) ⟨1,zero_lt_one⟩
  obtain ⟨s,d,e⟩ := exists_between p
  have sides : ({0,1} : Set I) ×ˢ univ ⊆ W := by
    rintro ⟨u,v⟩ ⟨h,_⟩
    change u = 0 ∨ u = 1 at h
    rcases h with rfl | rfl
    · exact b v
    · exact c v
  obtain ⟨N,V',f,_,g,j,h⟩ :=
    generalized_tube_lemma (isCompact_singleton.insert _) isCompact_univ w sides
  exact ⟨s,d,fun u => k ⟨l (mem_univ u),m ⟨d.le,e⟩⟩,N,f,g (Or.inl rfl),g (Or.inr rfl),
    fun _ v t => h ⟨v,j (mem_univ t)⟩⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
