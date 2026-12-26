module

public import MandelbrotArea.LaneRoofBasic

/-!
# Rails and separation of first-arrival prefixes in a passage
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {E : Passage S}
  {a b : ℂ} {M N V : Set ℂ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {s r β β' : ℝ} {ω ω' : List C(I,ℂ)}

public theorem Arrival.rail_of_leaf (h : s ∈ E.baseInterval)
    (u : Arrival f p (Passage.leaf_cont h) 0 a β b ω)
    (i : V ⊆ D b) (j : E.leaf s β ∈ V) : Rail E.floorSet V u.path := by
  have sub : Icc (0:ℝ) β ⊆ Icc 0 1 := Icc_subset_Icc le_rfl u.word.ends.2.1.time.2
  refine u.rail ?_ ⟨s,h,rfl⟩ j i ?_
  · exact fun _ x _ y e => (Passage.leaf_joint h h (sub x) (sub y) e).2
  · rintro x hx ⟨r,g,e⟩
    exact hx.1.ne (Passage.leaf_joint g h (left_mem_Icc.mpr zero_le_one)
      (sub ⟨hx.1.le,hx.2⟩) e).2

public theorem Arrival.separate_of_leaf (h : s ∈ E.baseInterval) (g : r ∈ E.baseInterval)
    (u : Arrival f p (Passage.leaf_cont h) 0 a β b ω)
    (v : Arrival f p (Passage.leaf_cont g) 0 a β' b ω')
    (e : s ≠ r) : Disjoint (range u.path) (range v.path) := by
  apply u.path_pair v
  intro x hx y hy q
  exact e (Passage.leaf_joint h g (Icc_subset_Icc le_rfl u.word.ends.2.1.time.2 hx)
    (Icc_subset_Icc le_rfl v.word.ends.2.1.time.2 hy) q).1

end MandelbrotArea.Periods.Renorm.Coverage.Surface
