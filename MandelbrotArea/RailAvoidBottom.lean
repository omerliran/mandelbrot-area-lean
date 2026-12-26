module

public import MandelbrotArea.RailAvoidBasic

/-!
# Square-root branches on an injective bottom arc
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {T : Set ℂ} {γ : C(I,ℂ)}

public theorem HasBranches.on_arc (i : Injective γ) (n : Disjoint (range γ) T) :
    ∃ C, HasBranches T (range γ) C := by
  have branch (z : ℂ) (h : z ∈ T) : ∃ F, BranchOn z (range γ) F := by
    have avoid (t : I) : γ t ≠ z := fun e => disjoint_left.mp n ⟨t, e⟩ h
    obtain ⟨x, sq⟩ := IsAlgClosed.exists_pow_nat_eq (γ 0 - z) (n := 2) (by decide)
    obtain ⟨_, step⟩ := rootStep_lift avoid sq
    obtain ⟨F, b, _⟩ := step.on_range i
    exact ⟨F, b⟩
  choose! C c using branch
  exact ⟨C, c⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
