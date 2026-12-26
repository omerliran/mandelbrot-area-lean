module

public import MandelbrotArea.ContactCapacity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Uniform overlap of separated charts

At any common point, the largest participating radius bounds the
distance to every participating center from above and below. Packing
then bounds the number of labels independently of their scales.
-/

open scoped Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

open Renorm.Visits.Punctures.Contacts

/-- A point in the region of a label is near its center but stays clear
of every mark on the scale of this label. -/
@[expose] public def region {ι : Type} (C c : ℝ) (X : Finset ι) (b : ι → ℂ)
    (r : ι → ℝ) (i : ι) : Set ℂ :=
  {y | dist y (b i) ≤ C*r i ∧ ∀ j ∈ X, c*r i ≤ dist y (b j)}

/-- The same overlap constant works for all finite families. -/
@[expose] public def OverlapBound (C c : ℝ) (N : ℕ) : Prop :=
  ∀ {ι : Type} (X : Finset ι) (b : ι → ℂ) (r : ι → ℝ),
    (∀ i ∈ X, 0 < r i) →
    (∀ i ∈ X, ∀ j ∈ X, i ≠ j → r i ≤ dist (b i) (b j)) →
    ∀ y : ℂ, (X.filter fun i ↦ y ∈ region C c X b r i).card ≤ N

public theorem overlap {C c : ℝ} (hc : 1 ≤ C) (hp : 0 < c) :
    ∃ N : ℕ, OverlapBound C c N := by
  have p : 0 < C := zero_lt_one.trans_le hc
  obtain ⟨N,cap⟩ := capacity C (div_pos hp p)
  refine ⟨N,?_⟩
  intro ι X b r pos sep y
  let I := X.filter fun i ↦ y ∈ region C c X b r i
  change I.card ≤ N
  rcases I.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨k,hk,largest⟩ := I.exists_max_image r h
  obtain ⟨mem,_,far⟩ := Finset.mem_filter.mp hk
  rw [← Fintype.card_coe]
  apply cap (fun i : ↥I ↦ b i.val) (a := y) (pos k mem)
  · intro i
    rw [dist_comm]
    exact (Finset.mem_filter.mp i.property).2.1.trans
      (mul_le_mul_of_nonneg_left (largest _ i.property) p.le)
  intro i j ne
  obtain ⟨ui,near,_⟩ := Finset.mem_filter.mp i.property
  apply le_trans _ (sep _ ui _ (Finset.mem_filter.mp j.property).1
    (fun e ↦ ne (Subtype.ext e)))
  rw [div_mul_eq_mul_div, div_le_iff₀ p, mul_comm (r i.val)]
  exact (far _ ui).trans near

/-- Several nodes may have the same label. Only their maximum
multiplicity enters the overlap estimate. -/
public theorem OverlapBound.nodes {C c : ℝ} {N d : ℕ} (h : OverlapBound C c N)
    {ι κ : Type} {X : Finset ι} {b : ι → ℂ} {r : ι → ℝ}
    (pos : ∀ i ∈ X, 0 < r i)
    (sep : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → r i ≤ dist (b i) (b j))
    {S : Finset κ} {label : κ → ι} {V : κ → Set ℂ}
    (labels : ∀ j ∈ S, label j ∈ X)
    (fibers : ∀ i ∈ X, (S.filter fun j ↦ label j = i).card ≤ d)
    (sub : ∀ j ∈ S, V j ⊆ region C c X b r (label j)) (y : ℂ) :
    (S.filter fun j ↦ y ∈ V j).card ≤ d*N := by
  let I := X.filter fun i ↦ y ∈ region C c X b r i
  let J := S.filter fun j ↦ y ∈ V j
  have f : Set.MapsTo label (↑J) (↑I) := by
    intro j hj
    obtain ⟨u,v⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨labels j u,sub j u v⟩
  have count (i) (hi : i ∈ I) : (J.filter fun j ↦ label j = i).card ≤ d := by
    apply le_trans _ (fibers i (Finset.mem_filter.mp hi).1)
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  change J.card ≤ d*N
  rw [Finset.card_eq_sum_card_fiberwise f]
  apply (Finset.sum_le_card_nsmul I _ d count).trans
  rw [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  exact Nat.mul_le_mul_left d (h X b r pos sep y)

end
end MandelbrotArea.Periods.Stationary
