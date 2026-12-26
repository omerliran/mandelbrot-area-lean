module

public import MandelbrotArea.ActiveMassBasic

/-!
# Integrating the count of active sheets
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {ι : Type} [Fintype ι] {Ω : ι → Set ℂ}

public theorem sheetCount_integral (k : ∀ j, MeasurableSet (Ω j)) (l : ∀ j, volume (Ω j) ≠ ⊤) :
    Integrable (sheetCount Ω) ∧ (∫ z, sheetCount Ω z) = ∑ j, volume.real (Ω j) := by
  let g := fun j => (Ω j).indicator (fun _ => (1 : ℝ))
  have ig : ∀ j ∈ Finset.univ, Integrable (g j) :=
    fun j _ => (integrable_indicator_iff (k j)).mpr (integrableOn_const (l j))
  refine ⟨integrable_finsetSum _ ig, ?_⟩
  exact (integral_finsetSum _ ig).trans (Finset.sum_congr rfl fun j _ =>
    integral_indicator_one (k j))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
