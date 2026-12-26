module

public import MandelbrotArea.NestedLiftBasic

/-!
# Clearing a single island while preserving the other islands and all marks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {K L : Set ℂ}

public theorem Layout.clear_one [Fintype Idx] (S : Layout Idx)
    (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) (i : Idx)
    (k : IsCompact K) (m : Disjoint K S.marks) (l : IsCompact L) (v : L ⊆ S.region) :
    ∃ A : I × ℂ → ℂ, Continuous A ∧ (∀ z, A (0,z) = z) ∧
      (∀ t, ∀ z ∈ L, A (t,z) = z) ∧ (∀ t, ∀ z ∉ S.marks, A (t,z) ∉ S.marks) ∧
      (∀ z ∈ K, A (1,z) ∉ S.island i) ∧
      (∀ j, j ≠ i → ∀ z ∉ S.island j, A (1,z) ∉ S.island j) := by
  let M := L ∪ ⋃ j : {j // j ≠ i}, S.island j.val
  have compact : IsCompact M :=
    l.union (isCompact_iUnion fun j => (S.closedChart j.val).compact)
  have sub : S.island i ⊆ Mᶜ := by
    intro z h q
    rcases q with t | t
    · exact (S.outside z).mp (v t) i h
    obtain ⟨j,u⟩ := mem_iUnion.mp t
    exact disjoint_left.mp (a j.property) u h
  obtain ⟨r,b,reg,inj,into⟩ := (S.closedChart i).grow compact.isClosed.isOpen_compl sub
  have pos := zero_lt_one.trans b
  obtain ⟨ψ,d,center⟩ := round_chart (c := 0) pos (by simpa using pos)
  let D := S.chart i '' ball 0 r
  have chart : DiskMap (S.chart i ∘ ψ) D :=
    DiskMap.of_bij (reg.comp d.analytic d.bij.mapsTo) (inj.bijOn_image.comp d.bij)
  have inside : S.island i ⊆ D := image_mono (closedBall_subset_ball b)
  have miss : (S.chart i ∘ ψ) 0 ∉ K := by
    rw [comp_apply,center]
    exact fun h => disjoint_left.mp m h ⟨i,rfl⟩
  obtain ⟨A,c,start,gone,keep⟩ :=
    Windows.clear_disk chart (S.closedChart i).compact inside k miss
  have other (t : I) (j : Idx) (q : j ≠ i) (z : ℂ) (h : z ∉ S.island j) :
      A (t,z) ∉ S.island j := by
    obtain ⟨stay,_,_,fixed⟩ := keep t
    by_cases u : z ∈ D
    · exact fun w => into.image_subset (stay z u) (Or.inr (mem_iUnion.mpr ⟨⟨j,q⟩,w⟩))
    rwa [fixed z u]
  refine ⟨A,c,start,?_,?_,gone,other 1⟩
  · intro t z h
    exact (keep t).2.2.2 z (fun w => into.image_subset w (Or.inl h))
  · rintro t z h ⟨j,e⟩
    obtain ⟨stay,_,unique,fixed⟩ := keep t
    by_cases u : z ∈ D
    · by_cases q : j = i
      · subst j
        rw [comp_apply,center] at unique
        exact h ⟨i,(unique z u e.symm).symm⟩
      exact into.image_subset (stay z u)
        (Or.inr (mem_iUnion.mpr ⟨⟨j,q⟩,e ▸ S.center_in j⟩))
    exact h ⟨j,e.trans (fixed z u)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
