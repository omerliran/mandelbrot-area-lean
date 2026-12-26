module

public import MandelbrotArea.LaneReachBasic

/-!
# Counting the union of finitely many bounded sets of arrivals
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Λ : Type} {q n : ℕ}

public theorem finite_union_size {A : Set Λ} {U : Λ → Set ℂ}
    (s : A.Finite) (b : A.ncard ≤ q)
    (h : ∀ l ∈ A, (U l).Finite ∧ (U l).ncard ≤ n) :
    (⋃ l ∈ A, U l).Finite ∧ (⋃ l ∈ A, U l).ncard ≤ q*n := by
  refine ⟨s.biUnion (fun l p => (h l p).1),le_trans ?_ (Nat.mul_le_mul_right n b)⟩
  clear b
  induction A,s using Set.Finite.induction_on with
  | empty => simp
  | @insert l A p s ih =>
    have t := ih (fun k m => h k (mem_insert_of_mem l m))
    rw [biUnion_insert,ncard_insert_of_notMem p s,Nat.succ_mul,add_comm]
    exact (ncard_union_le _ _).trans (Nat.add_le_add (h l (mem_insert _ _)).2 t)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
