module

public import MandelbrotArea.DiskSystemBasic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# A uniform block of close nested sets

Cover the ambient compact set by balls of radius δ/2. A witness of
failure at one block cannot share its ball with a witness from a later
block, since every later set lies in the end set of the earlier block.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

private theorem compact_blocks {α : Type*} [PseudoMetricSpace α] {A : Set α}
    (cp : IsCompact A) (step : ℕ) {δ : ℝ} (u : 0 < δ) :
    ∃ J : ℕ, ∀ D : ℕ → Set α, Antitone D → D 1 ⊆ A →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ J ∧ ∀ z ∈ D k, ∃ w ∈ D (k+step), dist z w < δ := by
  obtain ⟨S,_,fin,cov⟩ := cp.finite_cover_balls (half_pos u)
  let _ := fin.fintype
  let K := Fintype.card S
  let start (i : ℕ) := 1 + step*i
  have mono : Monotone start := fun _ _ p ↦ Nat.add_le_add_left (Nat.mul_le_mul_left step p) _
  refine ⟨start K,?_⟩
  intro D anti sub
  by_contra! fail
  have pick (i : Fin (K+1)) : ∃ z ∈ D (start i),
      ∀ w ∈ D (start i + step), δ ≤ dist z w :=
    fail _ (Nat.le_add_right _ _) (mono (Nat.le_of_lt_succ i.isLt))
  choose z hz far using pick
  have near (i : Fin (K+1)) : ∃ a : S, dist (z i) a.val < δ/2 := by
    have m : z i ∈ A := sub (anti (Nat.le_add_right _ _) (hz i))
    obtain ⟨a,h⟩ := mem_iUnion.mp (cov m)
    obtain ⟨v,w⟩ := mem_iUnion.mp h
    exact ⟨⟨a,v⟩,w⟩
  choose f hf using near
  have sep (i j : Fin (K+1)) (p : i < j) : f i ≠ f j := by
    intro eq
    have l : start i + step ≤ start j := by
      rw [show start i + step = start (i.val+1) by simp [start,Nat.mul_succ,Nat.add_assoc]]
      exact mono p
    have d := far i (z j) (anti l (hz j))
    have e := hf i
    rw [eq] at e
    linarith only [d,e,hf j,dist_triangle_right (z i) (z j) (f j).val]
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self K)
  exact (lt_or_gt_of_ne ne).elim (fun p ↦ sep i j p eq) (fun p ↦ sep j i p eq.symm)

/-- One block of eight pullbacks changes all points by less than δ in
the sense of distance to the smaller set. Its starting depth is bounded
uniformly over all nested families in the given closed disk. -/
public theorem blocks (r δ : ℝ) (u : 0 < δ) : ∃ J : ℕ, ∀ D : ℕ → Set ℂ,
    Antitone D → D 1 ⊆ closedBall (0:ℂ) r →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ J ∧ ∀ z ∈ D k, ∃ w ∈ D (k+8), dist z w < δ :=
  compact_blocks (isCompact_closedBall (0:ℂ) r) 8 u

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
