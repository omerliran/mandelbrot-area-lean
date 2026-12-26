module

public import MandelbrotArea.SingleTestBasic

/-!
# A common squared density for a finite family of strip tests
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Λ : Type}

public theorem StripCost.sum [Fintype Λ] {U : Λ → ℂ → ℝ} {r : Λ → ℝ}
    (h : ∀ i, StripCost (U i) (r i)) :
    StripCost (fun z => ∑ i, U i z) (∑ i, r i) ∧ ∀ i, U i ≤ fun z => ∑ j, U j z := by
  have k (i : Λ) (_ : i ∈ Finset.univ) := (h i).integrable
  refine ⟨⟨fun z => Finset.sum_nonneg (fun i _ => (h i).nonneg z),
    Finset.measurable_fun_sum _ (fun i _ => (h i).measurable),
    integrable_finsetSum _ k,?_⟩,?_⟩
  · rw [integral_finsetSum _ k]
    exact Finset.sum_le_sum fun i _ => (h i).bound
  intro i z
  exact Finset.single_le_sum (fun j _ => (h j).nonneg z) (Finset.mem_univ i)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
