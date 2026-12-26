module

public import MandelbrotArea.LaneWordsBasic

/-!
# Representative words from bounded choices at each terminal mark
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {n : ℕ} {U : Set ℂ} {p : ℂ → C(I,ℂ) → Prop}

public theorem word_codes
    (b : ∀ a, ∃ Z : Finset C(I,ℂ), Z.card ≤ n ∧
      ∀ τ, p a τ → ∃ ξ ∈ Z, Same U τ ξ) (q : ℕ) (a₀ : ℂ) :
    ∃ Z : Finset (List C(I,ℂ)), Z.card ≤ (1+n)^q ∧
      ∀ w, Follows p a₀ w → w.length ≤ q → ∃ y ∈ Z, MatchWord U w y := by
  induction q generalizing a₀ with
  | zero =>
    refine ⟨{[]},by simp,?_⟩
    intro w _ l
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero l)
    subst w
    exact ⟨[],Finset.mem_singleton_self _,List.Forall₂.nil⟩
  | succ q ih =>
    choose T size cover using ih
    obtain ⟨Z,z,first⟩ := b a₀
    let tails (ξ : C(I,ℂ)) := (T (ξ 1)).image (List.cons ξ)
    refine ⟨insert [] (Z.biUnion tails),?_,?_⟩
    · have s : (Z.biUnion tails).card ≤ Z.card * (1+n)^q :=
        Finset.card_biUnion_le_card_mul Z tails _ fun ξ _ =>
          Finset.card_image_le.trans (size (ξ 1))
      refine (Finset.card_insert_le _ _).trans ?_
      rw [pow_succ',add_mul,one_mul,add_comm ((1+n)^q)]
      exact Nat.add_le_add (s.trans (Nat.mul_le_mul_right _ z))
        (Nat.one_le_pow _ _ (Nat.add_pos_left Nat.one_pos _))
    intro w h l
    cases w with
    | nil => exact ⟨[],Finset.mem_insert_self _ _,List.Forall₂.nil⟩
    | cons τ w =>
      obtain ⟨ξ,i,r⟩ := first τ h.1
      have t : Follows p (ξ 1) w := by rw [r.one]; exact h.2
      obtain ⟨y,j,k⟩ := cover (ξ 1) w t (Nat.le_of_succ_le_succ l)
      refine ⟨ξ :: y,Finset.mem_insert_of_mem ?_,List.Forall₂.cons r k⟩
      exact Finset.mem_biUnion.mpr ⟨ξ,i,Finset.mem_image.mpr ⟨y,j,rfl⟩⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
