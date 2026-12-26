module

public import MandelbrotArea.FiniteExteriorAgree
public import MandelbrotArea.FiniteExteriorSigns
public import MandelbrotArea.FiniteExteriorRaw
public import MandelbrotArea.FiniteExteriorRepresentative

/-!
# Each finite inverse disk contains its designated inverse mark
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}
 {u₀ t₀ j₀ i₀ : ℕ}

/-- The closing push preserves each individual disk as a set.
Outside the central disk all points stay fixed. -/
public theorem MarkedBlock.push_hole (h : MarkedBlock r b m n x ψ φ s G k P)
    (a : i ≤ m) (l : u₀ ≤ 8*(m+1)) :
    P ⁻¹' hole m x ψ φ s G k u₀ i = hole m x ψ φ s G k u₀ i := by
  obtain ⟨K,_,sub,fix⟩ := h.push.support
  have e : K ⊆ hole m x ψ φ s G k (8*(m+1)) 0 := by
    rw [hole,turns_full (Nat.zero_le m)]
    exact sub.trans interior_subset
  ext z
  rw [mem_preimage]
  by_cases w : z ∈ K
  · have y := Push.keep P fix w
    rcases Nat.eq_zero_or_pos i with rfl | p
    · have s₀ := e.trans (show hole m x ψ φ s G k (8*(m+1)) 0 ⊆ hole m x ψ φ s G k u₀ 0 from
        h.block.frame.piece_anti h.block.slice G 0 (Nat.add_le_add_left (turns_mono m 0 l) k))
      exact iff_of_true (s₀ y) (s₀ w)
    have j := disjoint_left.mp (h.hole_disjoint (Nat.zero_le m) a p.ne (8*(m+1)) u₀)
    exact iff_of_false (j (e y)) (j (e w))
  rw [fix _ w]

public theorem MarkedBlock.preimage_hole (h : MarkedBlock r b m n x ψ φ s G k P)
    (a : i ≤ m) (l : u₀ ≤ 8*(m+1)) :
    (P ∘ quad x) ⁻¹' hole m x ψ φ s G k u₀ ((i+1)%(m+1)) =
      hole m x ψ φ s G k (u₀+1) i ∪ Neg.neg ⁻¹' hole m x ψ φ s G k (u₀+1) i := by
  rw [preimage_comp,h.push_hole (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m))) l,
    h.pull_hole a u₀]

/-- Until the additional holes are filled, each primary inverse disk
still contains exactly one inverse mark. -/
public theorem MarkedBlock.inverse_mark (h : MarkedBlock r b m n x ψ φ s G k P)
    (a : i ≤ m) (l : u₀+1 ≤ 8*(m+1)) (v : z ∈ hole m x ψ φ s G k (u₀+1) i)
    (e : z ∈ (P ∘ quad x) ⁻¹' labels m x) : z = (quad x)^[i] 0 := by
  have y : (P ∘ quad x) z ∈ hole m x ψ φ s G k u₀ ((i+1)%(m+1)) := by
    change z ∈ (P ∘ quad x) ⁻¹' hole m x ψ φ s G k u₀ ((i+1)%(m+1))
    rw [h.preimage_hole a (Nat.le_of_succ_le l)]
    exact Or.inl v
  have b' := Nat.le_of_lt_succ (Nat.mod_lt (i+1) (Nat.succ_pos m))
  have eq := (h.primary_mark b' (Nat.le_of_succ_le l) y e).trans (h.cycle.cycle i a).symm
  have sq : z^2 = ((quad x)^[i] 0)^2 := add_right_cancel (P.injective eq)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with d|d
  · exact d
  rcases Nat.eq_zero_or_pos i with rfl|p
  · simpa using d
  exfalso
  apply disjoint_left.mp (h.opposite p a l) v
  change -z ∈ hole m x ψ φ s G k (u₀+1) i
  rw [d,neg_neg]
  exact interior_subset (h.mark a l)

public theorem MarkedBlock.extra_mark (h : MarkedBlock r b m n x ψ φ s G k P)
    (a : i ≤ m) (l : u₀+1 ≤ 8*(m+1)) (v : -z ∈ hole m x ψ φ s G k (u₀+1) i)
    (e : z ∈ (P ∘ quad x) ⁻¹' labels m x) : z = -((quad x)^[i] 0) := by
  apply neg_eq_iff_eq_neg.mp
  apply h.inverse_mark a l v
  simpa only [mem_preimage,comp_apply,quad,neg_sq] using e

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
