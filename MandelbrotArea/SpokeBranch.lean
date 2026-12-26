module

public import MandelbrotArea.SpokeBasic

/-!
# Prescribing roots on arcs and joining the branches on compact spokes
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a y : ℂ} {Z U V : Set ℂ} {R : ℂ → ℂ → ℂ} {γ : C(I,ℂ)}

public theorem prescribed_branch (i : Injective γ) (n : a ∉ range γ)
    (h : y ^ 2 = γ 0 - a) :
    ∃ F, BranchOn a (range γ) F ∧ F (γ 0) = y := by
  have avoid (t : I) : γ t ≠ a := fun e => n ⟨t, e⟩
  obtain ⟨_, step⟩ := rootStep_lift avoid h
  obtain ⟨F, branch, start, _⟩ := step.on_range i
  exact ⟨F, branch, start⟩

public theorem HasBranches.union (l : HasBranches Z U R) (r : HasBranches Z V R)
    (u : IsCompact U) (v : IsCompact V) :
    HasBranches Z (U ∪ V) R := by
  intro z h
  refine ⟨(l z h).cont.union_of_isClosed (r z h).cont u.isClosed v.isClosed, ?_⟩
  rintro x (hx | hx)
  · exact (l z h).sq x hx
  · exact (r z h).sq x hx

end MandelbrotArea.Periods.Renorm.Coverage.Surface
