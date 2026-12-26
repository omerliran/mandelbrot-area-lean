module

public import MandelbrotArea.BufferedLaneBasic

/-!
# Counting starts by covering the ordered pairs of starts
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {h : ℕ}

public theorem bounded_graph {α : Type} {V : Set α} {L : α → Set α} (f : V.Finite)
    (c : ∀ i ∈ V, (L i).Finite ∧ (L i).ncard ≤ h)
    (d : ∀ i ∈ V, ∀ j ∈ V, i = j ∨ i ∈ L j ∨ j ∈ L i) :
    V.ncard ≤ 2*h+1 := by
  let pairs (i : α) := insert (i, i) ((Prod.mk i '' L i) ∪ ((fun j ↦ (j, i)) '' L i))
  have bound (i : α) (hi : i ∈ V) : (pairs i).Finite ∧ (pairs i).ncard ≤ 2*h+1 := by
    obtain ⟨fin, size⟩ := c i hi
    refine ⟨((fin.image _).union (fin.image _)).insert _, ?_⟩
    rw [two_mul]
    exact (ncard_insert_le _ _).trans (Nat.add_le_add_right ((ncard_union_le _ _).trans
      (Nat.add_le_add ((ncard_image_le fin).trans size) ((ncard_image_le fin).trans size))) 1)
  have cover : V ×ˢ V ⊆ ⋃ i ∈ V, pairs i := by
    rintro ⟨i, j⟩ ⟨hi, hj⟩
    rw [mem_iUnion₂]
    rcases d i hi j hj with rfl | a | a
    · exact ⟨i, hi, mem_insert _ _⟩
    · exact ⟨j, hj, mem_insert_of_mem _ (.inr ⟨i, a, rfl⟩)⟩
    · exact ⟨i, hi, mem_insert_of_mem _ (.inl ⟨j, a, rfl⟩)⟩
  obtain ⟨fin, size⟩ := pool_union f le_rfl bound
  have count := (ncard_le_ncard cover fin).trans size
  rw [ncard_prod] at count
  rcases Nat.eq_zero_or_pos V.ncard with z | pos
  · exact z.trans_le (Nat.zero_le _)
  · exact Nat.le_of_mul_le_mul_left count pos

end MandelbrotArea.Periods.Renorm.Coverage.Surface
