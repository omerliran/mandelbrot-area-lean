module

public import MandelbrotArea.StripEndOpen
public import MandelbrotArea.StripEndHull
public import MandelbrotArea.StripEndLocal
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
# The precise frontier and a disk chart on every lower level
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {i : Idx} {U V K L D : Set ℂ}
  {f g C : ℂ → ℂ} {h s t p r a b : ℝ} {x y z : ℂ} {N : ℕ}

/-- The only frontier points of the filled strip are those on the
specified horizontal level. -/
public theorem StripEnd.frontier_eq (d : StripEnd f K p) (h : 0 < t) (l : t < 1/2) :
    frontier (filledStrip f K t) = stripLevel f t := by
  have u := l.trans (half_lt_self one_pos)
  rw [(d.domain h l).1.frontier_eq]
  apply Subset.antisymm
  · rintro z ⟨m,n⟩
    rw [filledStrip,closure_union,d.disk_compact.isClosed.closure_eq] at m
    exact (d.closure_image u (m.resolve_left (fun y => n (.inl y)))).resolve_left n
  intro z m
  exact ⟨closure_mono (show f '' band t ⊆ filledStrip f K t from subset_union_right)
    (d.level_in h u m),fun n => disjoint_left.mp (d.level_out h l) n m⟩

public theorem StripEnd.closure_eq (d : StripEnd f K p) (h : 0 < t) (l : t < 1/2) :
    closure (filledStrip f K t) = filledStrip f K t ∪ stripLevel f t := by
  rw [← d.frontier_eq h l,(d.domain h l).1.frontier_eq]
  apply Subset.antisymm
  · exact fun _ j => or_iff_not_imp_left.mpr (fun k => ⟨j,k⟩)
  exact union_subset subset_closure sdiff_subset

/-- Each height below the middle gives a bounded disk domain,
with the origin of the chart chosen at any point of the physical disk. -/
public theorem StripEnd.disk (d : StripEnd f K p) (h : 0 < t) (l : t < 1/2) (m : x ∈ K) :
    ∃ g, DiskMap g (filledStrip f K t) ∧ g 0 = x := by
  have v := l.trans (half_lt_self one_pos)
  obtain ⟨o,y⟩ := d.domain h l
  exact disk_of_connected_frontier o y.isPreconnected (d.bounded v)
    (by rw [d.frontier_eq h l]; exact d.connected_level h v) (.inl m)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
