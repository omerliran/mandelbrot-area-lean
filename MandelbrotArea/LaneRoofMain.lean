module

public import MandelbrotArea.LaneRoofTrim
public import MandelbrotArea.LaneRoofTip
public import MandelbrotArea.LaneRoofArm
public import MandelbrotArea.LaneRoofBottom
public import MandelbrotArea.LaneRoofEdge
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Comparing two retained verticals up to their first physical stop
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {l : Lane S}
  {a b z w : ℂ} {M N K U V : Set ℂ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {Z T : Set ℂ} {C R : ℂ → ℂ → ℂ} {s r t y : ℝ}
  {L : ℝ → ℂ} {cL : ContinuousOn L (Icc 0 1)}
  {α β α' β' : ℝ} {ω ω' : List C(I,ℂ)}
  {F : ∀ b ∈ M, DiskRoof (D b) Z}

/-- The bottom of the entire box lies on the same starting disk, fixed
even before deleting exceptional verticals. -/
public theorem Arrival.floor_in (h : s ∈ E.baseInterval)
    (u : Arrival f p (Passage.leaf_cont h) 0 a β b ω)
    (q : S.AtDisks K D) (i : K ⊆ M) : E.floorSet ⊆ D a := by
  obtain ⟨z,g,d⟩ := E.floor_edge q
  have e := d.trans (f.layer.pointed _ (p (i g))).compact.isClosed.frontier_subset
  have y : E.leaf s 0 ∈ E.floorSet := ⟨s,h,rfl⟩
  have m : z = a := by
    by_contra r
    exact disjoint_left.mp (f.layer.apart _ (p (i g)) _ (p u.word.ends.1.mark) r)
      (e y) u.word.ends.1.point
  rwa [m] at e

/-- Two distinct retained verticals with the same start and stop meet
the hypotheses of the sign comparison, with a common bottom and a
roof inside the terminal disk. -/
public theorem Arrival.lane_pair (h : s ∈ E.trimmed (roofExceptions F))
    (g : r ∈ E.trimmed (roofExceptions F))
    (u : Arrival f p (Passage.leaf_cont (Passage.trimmed_base h)) 0 a β b ω)
    (v : Arrival f p (Passage.leaf_cont (Passage.trimmed_base g)) 0 a β' b ω')
    (e : s ≠ r) (q : S.AtDisks K D) (i : K ⊆ M) (n : Disjoint E.floorSet Z) :
    let d := F b u.word.ends.2.1.mark
    let V := d.join (E.leaf s β) (E.leaf r β')
    RailPair E.floorSet V u.path v.path ∧
      Disjoint (railSet E.floorSet V u.path v.path) Z ∧ V ⊆ D b ∧ HasBranches Z V d.choice := by
  let d := F b u.word.ends.2.1.mark
  have x := u.good_tip h
  have y := v.good_tip g
  have m := d.join_sub x y
  have j := Passage.trimmed_base h
  have k := Passage.trimmed_base g
  have w := u.floor_in j q i
  have z := f.layer.apart a (p u.word.ends.1.mark) b (p u.word.ends.2.1.mark) u.distinct
  exact ⟨⟨E.floor_compact,d.join_compact x y,z.mono w m,
    u.rail_of_leaf j m (.inl (d.tip x)),v.rail_of_leaf k m (.inr (d.tip y)),
    u.separate_of_leaf j k v e⟩,
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨n,d.join_off x y⟩,
      disjoint_union_left.mpr ⟨u.path_off h,v.path_off g⟩⟩,m,d.join_branches x y⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
