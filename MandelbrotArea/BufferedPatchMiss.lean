module

public import MandelbrotArea.BufferedPatchBasic

/-!
# The complement of a lifted component is open in the covering disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {P : ℂ → ℂ} {U Y : Set ℂ}

public theorem PuncturedLayout.open_outside (q₀ : PuncturedLayout B U P)
    (y₀ : Y ∈ B.lifted P) : IsOpen (disk \ Y) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz ↦ ?_
  obtain ⟨K, k, h, sub⟩ := exists_compact_subset open_disk hz.1
  have out : z ∈ (K ∩ Y)ᶜ := fun e ↦ hz.2 e.2
  have o := (q₀.inter_compact y₀ k sub).isClosed.isOpen_compl
  refine mem_of_superset (inter_mem (mem_interior_iff_mem_nhds.mp h) (o.mem_nhds out)) ?_
  exact fun _ e ↦ ⟨sub e.1, fun i ↦ e.2 ⟨e.1, i⟩⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
