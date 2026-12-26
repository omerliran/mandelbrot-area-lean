module

public import MandelbrotArea.FiniteExteriorBasic

/-!
# Cyclic labels and their full inverse under the pushed quadratic map
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m i : ℕ} {x z : ℂ} {P : ℂ ≃ₜ ℂ}

public theorem Cycles.iterate_label (h : Cycles m x P) (a : i ≤ m) (j : ℕ) :
    (P ∘ quad x)^[j] ((quad x)^[i] 0) = (quad x)^[(i+j)%(m+1)] 0 := by
  induction j with
  | zero => rw [iterate_zero_apply, Nat.add_zero, Nat.mod_eq_of_lt (Nat.lt_succ_of_le a)]
  | succ j ih =>
    rw [iterate_succ_apply', ih, comp_apply, h.cycle _ (Nat.le_of_lt_succ
      (Nat.mod_lt _ (Nat.succ_pos m))), Nat.mod_add_mod, Nat.add_assoc]

public theorem Cycles.period (h : Cycles m x P) (a : z ∈ labels m x) :
    (P ∘ quad x)^[m+1] z = z := by
  obtain ⟨i, p, rfl⟩ := a
  rw [h.iterate_label p, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_le p)]

private lemma Cycles.forward_labels (h : Cycles m x P) :
    MapsTo (P ∘ quad x) (labels m x) (labels m x) := by
  rintro _ ⟨i, p, rfl⟩
  exact ⟨_, Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m)), (h.cycle i p).symm⟩

public theorem Cycles.negative (h : Cycles m x P) :
    (P ∘ quad x) ⁻¹' labels m x = labels m x ∪ Neg.neg ⁻¹' labels m x := by
  ext y
  change (P ∘ quad x) y ∈ labels m x ↔ y ∈ labels m x ∨ -y ∈ labels m x
  constructor
  · intro a
    let w := (P ∘ quad x)^[m] ((P ∘ quad x) y)
    have b : w ∈ labels m x := h.forward_labels.iterate m a
    have e : P (quad x w) = P (quad x y) := by
      simpa only [iterate_succ_apply', w, comp_apply] using h.period a
    have sq : w ^ 2 = y ^ 2 := add_right_cancel (P.injective e)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with t | t
    · exact Or.inl (t ▸ b)
    · exact Or.inr (t ▸ b)
  · rintro (a | a)
    · exact h.forward_labels a
    · simpa only [comp_apply, quad, neg_sq] using h.forward_labels a

public theorem Cycles.unique (h : Cycles m x P) (a : z ∈ labels m x) (b : -z ∈ labels m x) :
    z = 0 := by
  apply neg_eq_self.mp
  calc
    -z = (P ∘ quad x)^[m+1] (-z) := (h.period b).symm
    _ = (P ∘ quad x)^[m+1] z := by simp only [iterate_succ_apply, comp_apply, quad, neg_sq]
    _ = z := h.period a

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
