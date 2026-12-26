module

public import MandelbrotArea.VisitPoolBasic

/-!
# A uniform cardinality bound for a finite union of visit pools
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {h b₁ : ℕ}

public theorem pool_union {ι₀ κ₀ : Type} {T : Set ι₀} {V : ι₀ → Set κ₀}
    (f₁ : T.Finite) (q : T.ncard ≤ h) (r₀ : ∀ i ∈ T, (V i).Finite ∧ (V i).ncard ≤ b₁) :
    (⋃ i ∈ T, V i).Finite ∧ (⋃ i ∈ T, V i).ncard ≤ h * b₁ := by
  refine ⟨f₁.biUnion (fun i p => (r₀ i p).1),le_trans ?_ (Nat.mul_le_mul_right b₁ q)⟩
  clear q
  induction T,f₁ using Set.Finite.induction_on with
  | empty => simp
  | @insert i T p f ih =>
    have rest := ih (fun j m => r₀ j (mem_insert_of_mem i m))
    rw [biUnion_insert,ncard_insert_of_notMem p f,Nat.succ_mul,add_comm]
    exact (ncard_union_le _ _).trans (Nat.add_le_add (r₀ i (mem_insert _ _)).2 rest)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
