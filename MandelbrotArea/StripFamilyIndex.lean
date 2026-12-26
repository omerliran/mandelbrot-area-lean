module

public import MandelbrotArea.StripFamilyBasic

/-!
# Indexing raw sheets by their values at the disk center
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {x : ℂ} {n : ℕ}

public theorem sheetIndex_exists (m₀ : Disjoint B.region (rawPost x n)) :
    ∃ (ι : Type) (_ : Fintype ι) (Φ : ι → ℂ → ℂ), SheetIndex B x n Φ := by
  let roots := (quad x)^[n] ⁻¹' {B.proj 0}
  have fin : roots.Finite := pushed_finite x (Homeomorph.refl ℂ) n (B.proj 0)
  have through (a : roots) : ∃ F, RawSheet x n B.proj F ∧ F 0 = a.val :=
    rawSheet_through B.cover m₀ center_disk a.property
  choose Φ sheet at_zero using through
  refine ⟨roots, fin.fintype, Φ, sheet, ?_, ?_⟩
  · intro i j eq
    exact Subtype.ext ((at_zero i).symm.trans (eq.trans (at_zero j)))
  · intro y e
    exact ⟨⟨y, e⟩, at_zero ⟨y, e⟩⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
