module

public import MandelbrotArea.BoxStopBasic

/-!
# Splitting transverse mass across three families of physical leaves
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {P₁ P₂ : (ℝ → ℂ) → Prop}

public theorem Layout.split_transverse (A : Layout Idx) [Fintype (Lane A)]
    {R : (ℝ → ℂ) → Prop}
    (h : ∀ L ∈ A.physicalLeaves, P₁ L ∨ P₂ L ∨ R L) :
    A.transverse (fun _ => True) ≤ A.transverse P₁ + A.transverse P₂ + A.transverse R := by
  rw [add_assoc]
  calc
    _ ≤ A.transverse (fun L => P₁ L ∨ P₂ L ∨ R L) :=
      A.transverse_local fun L l _ => h L l
    _ ≤ A.transverse P₁ + A.transverse (fun L => P₂ L ∨ R L) :=
      A.transverse_or P₁ _
    _ ≤ _ := add_le_add le_rfl (A.transverse_or P₂ R)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
