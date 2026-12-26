module

public import MandelbrotArea.PairMassBasic

/-!
# A finite union bound for the transverse measure
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type}

public theorem Layout.transverse_union (A : Layout Idx) [Fintype (Lane A)]
    {ι : Type} (D : Finset ι) (U : ι → (ℝ → ℂ) → Prop) (r : ℝ)
    (h : ∀ i ∈ D, A.transverse (U i) ≤ r) :
    A.transverse (fun L => ∃ i ∈ D, U i L) ≤ D.card * r := by
  induction D using Finset.induction_on with
  | empty => simp [A.transverse_false]
  | @insert i D hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    refine le_trans (A.transverse_mono ?_) ((A.transverse_or (U i) (fun L => ∃ j ∈ D, U j L)).trans
      (add_le_add (h i (Finset.mem_insert_self _ _)) (ih fun j q => h j (Finset.mem_insert_of_mem q))))
    rintro L ⟨j, q, w⟩
    rcases Finset.mem_insert.mp q with rfl | v
    · exact Or.inl w
    exact Or.inr ⟨j, v, w⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
