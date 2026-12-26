module

public import MandelbrotArea.MarkedJoinBasic
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Ring

/-!
# Counts of inverse marks and regular sheets

Choose one square root over each target. Its negative supplies a second
copy of the target, and the two copies overlap only above the critical
value. Iterating the count gives the sizes on both sides of the sheet tree.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {x z : ℂ} {P : ℂ ≃ₜ ℂ} {A : Set ℂ}

private lemma count_step (x : ℂ) (P : ℂ ≃ₜ ℂ) (s : A.Finite) :
    ((P ∘ quad x) ⁻¹' A).Finite ∧
      ((P ∘ quad x) ⁻¹' A).ncard + (if P x ∈ A then 1 else 0) = 2*A.ncard := by
  choose g sq using fun y : ℂ => IsAlgClosed.exists_pow_nat_eq (P.symm y - x) (by decide : 0 < 2)
  have a : LeftInverse (P ∘ quad x) g := by
    intro y
    rw [comp_apply,quad,sq,sub_add_cancel,P.apply_symm_apply]
  have b : LeftInverse (P ∘ quad x) (fun y => -g y) := by
    intro y
    simpa only [comp_apply,quad,neg_sq] using a y
  have zero : g (P x) = 0 := by
    rw [← sq_eq_zero_iff,sq,P.symm_apply_apply,sub_self]
  have union : (P ∘ quad x) ⁻¹' A = g '' A ∪ (fun y => -g y) '' A := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · intro z hz
      let y := (P ∘ quad x) z
      have e : z^2 = (g y)^2 := add_right_cancel (P.injective (a y).symm)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with u|u
      · exact Or.inl ⟨y,hz,u.symm⟩
      exact Or.inr ⟨y,hz,u.symm⟩
    · rintro _ ⟨y,hy,rfl⟩
      rwa [mem_preimage,a y]
    · rintro _ ⟨y,hy,rfl⟩
      rwa [mem_preimage,b y]
  have inter : g '' A ∩ (fun y => -g y) '' A = if P x ∈ A then {0} else ∅ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨y,hy,rfl⟩,⟨w,_,e⟩⟩
      have t : w = y := (b w).symm.trans ((congrArg (P ∘ quad x) e).trans (a y))
      subst w
      have u : g y = 0 := neg_eq_self.mp e
      have v : P x = y := a.injective (zero.trans u.symm)
      rw [ite_eq_left (v.symm ▸ hy),u]
      exact mem_singleton _
    · split
      next h =>
        exact singleton_subset_iff.mpr ⟨⟨P x,h,zero⟩,⟨P x,h,by simp only [zero,neg_zero]⟩⟩
      next => exact empty_subset _
  have e := ncard_union_add_ncard_inter _ _ (s.image g) (s.image (fun y => -g y))
  rw [inter,ncard_image_of_injective _ a.injective,ncard_image_of_injective _ b.injective] at e
  rw [union,two_mul]
  refine ⟨(s.image _).union (s.image _),?_⟩
  by_cases h : P x ∈ A <;> simpa only [h,ite_true,ite_false,ncard_singleton,ncard_empty] using e

/-- The full inverse of a finite forward invariant set containing the
critical value loses exactly one point at each pullback step. -/
public theorem inverse_marks_size (s : A.Finite) (f : MapsTo (P ∘ quad x) A A)
    (c : P x ∈ A) (j : ℕ) :
    ((P ∘ quad x)^[j] ⁻¹' A).Finite ∧
      ((P ∘ quad x)^[j] ⁻¹' A).ncard = 2^j*(A.ncard-1)+1 := by
  induction j with
  | zero =>
    have pos := (ncard_pos s).mpr ⟨_,c⟩
    rw [iterate_zero,preimage_id,pow_zero,one_mul,Nat.sub_add_cancel pos]
    exact ⟨s,rfl⟩
  | succ j ih =>
    rw [iterate_succ,preimage_comp]
    obtain ⟨fin,n⟩ := count_step x P ih.1
    have mem : P x ∈ (P ∘ quad x)^[j] ⁻¹' A := f.iterate j c
    rw [ite_eq_left mem,ih.2] at n
    refine ⟨fin,Nat.add_right_cancel (n.trans ?_)⟩
    rw [pow_succ]
    ring

/-- Every target avoiding the entire critical value orbit doubles
in size at each pullback step. -/
public theorem inverse_regular_size (s : A.Finite)
    (off : ∀ j : ℕ, (P ∘ quad x)^[j] (P x) ∉ A) (j : ℕ) :
    ((P ∘ quad x)^[j] ⁻¹' A).Finite ∧
      ((P ∘ quad x)^[j] ⁻¹' A).ncard = 2^j*A.ncard := by
  induction j with
  | zero =>
    rw [iterate_zero,preimage_id,pow_zero,one_mul]
    exact ⟨s,rfl⟩
  | succ j ih =>
    rw [iterate_succ,preimage_comp]
    obtain ⟨fin,n⟩ := count_step x P ih.1
    have ne : P x ∉ (P ∘ quad x)^[j] ⁻¹' A := off j
    rw [ite_eq_right ne,add_zero,ih.2,← mul_assoc,← pow_succ'] at n
    exact ⟨fin,n⟩

public theorem Cycles.labels_size (h : Cycles m x P) :
    (labels m x).Finite ∧ (labels m x).ncard = m+1 := by
  let g := fun i : Fin (m+1) => (quad x)^[i.val] 0
  have inj : Injective g :=
    fun i j e => Fin.ext (h.distinct (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) e)
  have eq : labels m x = range g := by
    ext y
    constructor
    · rintro ⟨i,hi,e⟩
      exact ⟨⟨i,Nat.lt_succ_of_le hi⟩,e⟩
    rintro ⟨i,e⟩
    exact ⟨i.val,Nat.le_of_lt_succ i.isLt,e⟩
  rw [eq,ncard_range_of_injective inj,Nat.card_fin]
  exact ⟨finite_range _,rfl⟩

private lemma Cycles.invariant_marks (h : Cycles m x P) (p : 0 < m) :
    MapsTo (P ∘ quad x) (labels m x) (labels m x) ∧ P x ∈ labels m x := by
  constructor
  · rintro _ ⟨i,hi,rfl⟩
    exact ⟨_,Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m)),(h.cycle i hi).symm⟩
  refine ⟨1,p,?_⟩
  have e := h.cycle 0 (Nat.zero_le m)
  rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ p),iterate_zero_apply,quad,
    zero_pow (by decide : 2 ≠ 0),zero_add] at e
  exact e.symm

public theorem Cycles.count (h : Cycles m x P) (p : 0 < m) (j : ℕ) :
    ((P ∘ quad x)^[j] ⁻¹' labels m x).Finite ∧
      ((P ∘ quad x)^[j] ⁻¹' labels m x).ncard = 2^j*m+1 := by
  obtain ⟨f,c⟩ := h.invariant_marks p
  obtain ⟨s,e⟩ := h.labels_size
  simpa only [e,Nat.add_sub_cancel] using inverse_marks_size s f c j

public theorem Cycles.sheets (h : Cycles m x P) (p : 0 < m) (j : ℕ)
    (a : z ∉ labels m x) :
    ((P ∘ quad x)^[j] ⁻¹' {z}).Finite ∧ ((P ∘ quad x)^[j] ⁻¹' {z}).ncard = 2^j := by
  obtain ⟨f,c⟩ := h.invariant_marks p
  have off (i : ℕ) : (P ∘ quad x)^[i] (P x) ∉ ({z} : Set ℂ) := by
    rintro (e : (P ∘ quad x)^[i] (P x) = z)
    exact a (e ▸ f.iterate i c)
  simpa only [ncard_singleton,mul_one] using inverse_regular_size (finite_singleton z) off j

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
