module

public import MandelbrotArea.NestedLiftDomain
public import MandelbrotArea.NestedLiftClear
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Relative deformation of paths in nested exteriors
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {B D S : Layout Idx} {i j : Idx} {U V K L : Set ℂ}
  {f g F P C : ℂ → ℂ} {x y z : ℂ} {γ β : I → ℂ} {H : I × I → ℂ}
  {A : I × ℂ → ℂ}

/-- A path in the larger exterior between points of the smaller
exterior deforms, fixing its ends, to one inside the smaller
exterior. A second clearance keeps the whole deformation inside
the larger exterior, even for nonconcentric nested disks. -/
public theorem NestedEnds.deform [Fintype Idx] (h : NestedEnds B D)
    (c : Continuous γ) (m : ∀ t, γ t ∈ D.region)
    (a : γ 0 ∈ B.region) (b : γ 1 ∈ B.region) :
    ∃ H : I × I → ℂ, Continuous H ∧ (∀ q, H q ∈ D.region) ∧
      (∀ t, H (0,t) = γ t) ∧ (∀ t, H (1,t) ∈ B.region) ∧
      (∀ t, H (t,0) = γ 0) ∧ (∀ t, H (t,1) = γ 1) := by
  have miss : Disjoint (range γ) B.marks := by
    rw [h.marks]
    exact D.avoids_marks.mono_left (range_subset_iff.mpr m)
  have endpoints : {γ 0,γ 1} ⊆ B.region := insert_subset a (singleton_subset_iff.mpr b)
  obtain ⟨A,g⟩ := B.clear_trace h.apart (isCompact_range c) miss
    (isCompact_singleton.insert _) endpoints
  let R : I × I → ℂ := fun q => A (q.1,γ q.2)
  have w : Continuous R := g.cont.comp (continuous_fst.prodMk (c.comp continuous_snd))
  have n : Disjoint (range R) D.marks := by
    rw [← h.marks]
    apply disjoint_left.mpr
    rintro _ ⟨q,rfl⟩
    exact g.avoid _ _ (mem_range_self q.2)
  let β : I → ℂ := fun t => R (1,t)
  have v : Continuous β := w.comp (continuous_const.prodMk continuous_id)
  have s (t : I) : β t ∈ B.region := g.finish _ (mem_range_self t)
  have rel : range γ ∪ range β ⊆ D.region := union_subset
    (range_subset_iff.mpr m) ((range_subset_iff.mpr s).trans h.region)
  obtain ⟨Q,f⟩ := D.clear_trace h.inner_apart (isCompact_range w) n
    ((isCompact_range c).union (isCompact_range v)) rel
  have keep (t : I) : Q (1,γ t) = γ t := f.fixed _ _ (.inl (mem_range_self t))
  refine ⟨fun q => Q (1,R q),f.cont.comp (continuous_const.prodMk w),
    fun q => f.finish _ (mem_range_self q),?_,?_,?_,?_⟩
  · intro t
    change Q (1,A (0,γ t)) = γ t
    rw [g.start,keep]
  · intro t
    change Q (1,β t) ∈ B.region
    rw [f.fixed 1 _ (.inr (mem_range_self t))]
    exact s t
  · intro t
    change Q (1,A (t,γ 0)) = γ 0
    rw [g.fixed _ _ (by simp),keep]
  intro t
  change Q (1,A (t,γ 1)) = γ 1
  rw [g.fixed _ _ (by simp),keep]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
