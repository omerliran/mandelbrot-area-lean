module

public import MandelbrotArea.WindowTransferBasic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# A repeated visit along geometrically spaced itinerary times
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

/-- A fixed finite list of times suffices to find two close values
with the earlier time at most half the later one. -/
public theorem collision {L δ : ℝ} (l : 0 < L) (d : 0 < δ) (m : ℕ) :
    ∃ M : ℕ, m ≤ M ∧ ∀ h : ℕ → ℂ, (∀ j ≤ M, ‖h j‖ ≤ L) →
      ∃ n i : ℕ, m ≤ n ∧ n ≤ M ∧ i < n ∧ i*2 ≤ n ∧ ‖h n - h i‖ < δ/2 := by
  obtain ⟨S,_,s,u⟩ :=
    (isCompact_closedBall (0:ℂ) (L+L)).finite_cover_balls (half_pos (half_pos d))
  let _ := s.fintype
  let K := Fintype.card S
  let T (j : ℕ) := (m+1)*2^j
  have mono : Monotone T := fun _ _ w ↦
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) w)
  have start (j : ℕ) : m+1 ≤ T j := by
    simpa [T] using mono (Nat.zero_le j)
  refine ⟨T K,(Nat.le_succ m).trans (start K),?_⟩
  intro h b
  have finish (i : Fin (K+1)) : T i ≤ T K := mono (Nat.le_of_lt_succ i.isLt)
  have pick (i : Fin (K+1)) : ∃ a : S, dist (h (T i)) a.val < δ/2/2 := by
    have hi := (b _ (finish i)).trans (le_add_of_nonneg_right l.le)
    obtain ⟨a,v⟩ := mem_iUnion.mp (u (mem_closedBall_zero_iff.mpr hi))
    obtain ⟨y,z⟩ := mem_iUnion.mp v
    exact ⟨⟨a,y⟩,z⟩
  choose f w using pick
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self K)
  obtain ⟨i,j,lt,eq⟩ : ∃ i j : Fin (K+1), i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne ne with a|a
    · exact ⟨i,j,a,e⟩
    · exact ⟨j,i,a,e.symm⟩
  have dbl : T i * 2 ≤ T j := by
    rw [show T i * 2 = T (i.val + 1) by simp [T,pow_succ,mul_assoc]]
    exact mono lt
  have strict : T i < T j := by
    have p := start i
    omega
  refine ⟨T j,T i,(Nat.le_succ m).trans (start j),finish j,strict,dbl,?_⟩
  rw [← dist_eq_norm]
  have a := w i
  rw [eq] at a
  linarith only [a,w j,dist_triangle_right (h (T j)) (h (T i)) (f j).val]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
