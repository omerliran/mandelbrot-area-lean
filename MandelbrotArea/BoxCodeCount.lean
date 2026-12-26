module

public import MandelbrotArea.BoxCodeBasic

/-!
# Counting the primary labels
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m : ℕ}

public theorem label_pool (c : Cycles m x P) :
    ∃ U : Finset ℂ, U.card = m+1 ∧ ∀ a, a ∈ U ↔ a ∈ labels m x := by
  refine ⟨(Finset.range (m + 1)).image (fun i => (quad x)^[i] 0), ?_, ?_⟩
  · rw [Finset.card_image_iff.mpr, Finset.card_range]
    intro i hi j hj eq
    exact c.distinct (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) eq
  · intro a
    simp only [Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff, labels, mem_ofPred_eq]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
