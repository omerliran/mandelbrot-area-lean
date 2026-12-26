module

public import MandelbrotArea.ColumnBudgetBasic

/-!
# The area budget for disjoint measurable subsets of the core
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx Λ : Type}

public theorem Layout.sum_mass [Fintype Idx] [Fintype Λ] (S : Layout Idx) (A : Λ → Set ℂ)
    (m : ∀ i, MeasurableSet (A i)) (c : ∀ i, A i ⊆ S.core)
    (d : Pairwise (fun i j => Disjoint (A i) (A j))) :
    ∑ i, S.mass (A i) ≤ 2 * π * Fintype.card Idx := by
  obtain ⟨a,b⟩ := S.core_area
  unfold mass
  rw [← integral_iUnion_fintype m d (fun i => a.mono_set (c i))]
  exact (setIntegral_mono_set a (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ j => iUnion_subset c j)).trans b

end MandelbrotArea.Periods.Renorm.Coverage.Surface
