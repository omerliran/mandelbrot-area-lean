module

public import MandelbrotArea.SweepRadialBasic

/-!
# A common pole outside the closed islands and all the strips
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Λ Idx : Type} {S : Layout Idx}

public theorem Sweep.pole [Finite Λ] [Finite Idx] (W : Sweep Λ S.marks) :
    ∃ a : ℝ, (a : ℂ) ∉ S.marks ∧ (∀ i, (a : ℂ) ∉ S.island i) ∧
      ∀ l p, W.atPt l p ≠ (a : ℂ) := by
  have h : IsCompact (⋃ i, S.island i) :=
    isCompact_iUnion fun i => (S.closedChart i).compact
  obtain ⟨a,m,q⟩ := W.bounded h
  have outside : ∀ i, (a : ℂ) ∉ S.island i :=
    fun i u => m (mem_iUnion.mpr ⟨i,u⟩)
  refine ⟨a,?_,outside,q⟩
  rintro ⟨i,e⟩
  apply outside i
  rw [← e]
  exact S.center_in i

end MandelbrotArea.Periods.Renorm.Coverage.Surface
