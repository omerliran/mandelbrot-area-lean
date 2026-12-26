module

public import MandelbrotArea.CapClockBasic
import Mathlib.Topology.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The three time ranges of a capped path
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U : Set ℂ} {x y : ℂ} {γ η ρ : C(I,ℂ)}

public theorem cap_times (t : I) :
    (∃ s, t = leftCut s) ∨ (∃ s, t = tipTime 1 s) ∨ (∃ s, t = rightCut s) := by
  rcases le_total t.val (1/4) with l | l
  · refine Or.inl ⟨⟨4*t.val,by constructor <;> linarith [t.2.1]⟩,Subtype.ext ?_⟩
    change t.val = 4*t.val/4
    ring
  right
  rcases le_total t.val (1/2) with h | h
  · refine Or.inl ⟨⟨4*t.val-1,by constructor <;> linarith⟩,Subtype.ext ?_⟩
    change t.val = AffineMap.lineMap (1/4:ℝ) (1-1/2) (4*t.val-1)
    rw [AffineMap.lineMap_apply_ring]
    ring
  refine Or.inr ⟨⟨2*(1-t.val),by constructor <;> linarith [t.2.2]⟩,Subtype.ext ?_⟩
  change t.val = 1-2*(1-t.val)/2
  ring

public theorem splice_inside (p : γ 1 = η 0) (h : ∀ u, γ u ∈ U) (k : ∀ u, η u ∈ U) :
    ∀ u, splice γ η p u ∈ U := by
  let A : Path (γ 0) (γ 1) := ⟨γ,rfl,rfl⟩
  let B : Path (γ 1) (η 1) := ⟨η,p.symm,rfl⟩
  change ∀ u, A.trans B u ∈ U
  rw [← range_subset_iff,Path.trans_range]
  exact union_subset (range_subset_iff.mpr h) (range_subset_iff.mpr k)

public theorem CapJoin.inside (h : CapJoin M U U x y γ η ρ) (m : ∀ u, η u ∈ U) :
    ∀ u, h.path u ∈ U :=
  splice_inside h.meet (splice_inside h.start h.first.inside m)
    (fun u => h.last.inside (unitInterval.symm u))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
