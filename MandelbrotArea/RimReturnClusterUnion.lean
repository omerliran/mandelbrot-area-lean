module

public import MandelbrotArea.RimReturnOverlap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Connected unions of intersecting compact subdisks
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Overlap

variable {ι : Type*} {A C : ι → Set ℂ} {U V : Set ℂ} {I : Finset ι}

public lemma part (t : IsPreconnected U) (h : U ⊆ V ∪ ⋃ j ∈ I, A j)
    (a : IsClosed V) (b : ∀ j ∈ I, IsClosed (A j))
    (p : ∀ j ∈ I, IsPreconnected (A j)) (m : (U ∩ V).Nonempty)
    (x₀ : x ∈ U) (x₁ : x ∉ V) :
    ∃ S, x ∈ S ∧ IsPreconnected S ∧ S ⊆ ⋃ j ∈ I, A j ∧ (V ∩ S).Nonempty := by
  classical
  let W := ⋃ j ∈ I, A j
  let S := connectedComponentIn W x
  have x₂ : x ∈ S := mem_connectedComponentIn ((h x₀).resolve_left x₁)
  have h₀ : S ⊆ W := connectedComponentIn_subset W x
  have y (j) (k : j ∈ I) (w : (A j ∩ S).Nonempty) : A j ⊆ S := by
    obtain ⟨z,l,e⟩ := w
    unfold S
    rw [connectedComponentIn_eq e]
    exact (p _ k).subset_connectedComponentIn l (subset_biUnion_of_mem k)
  refine ⟨S,x₂,isPreconnected_connectedComponentIn,h₀,?_⟩
  let J := I.filter fun j ↦ (A j ∩ S).Nonempty
  let K := I.filter fun j ↦ ¬(A j ∩ S).Nonempty
  have e : S = ⋃ j ∈ J, A j := by
    ext z
    constructor
    · intro l
      obtain ⟨j,k,w⟩ := mem_iUnion₂.mp (h₀ l)
      exact mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨k,⟨z,w,l⟩⟩,w⟩
    intro l
    obtain ⟨j,k,w⟩ := mem_iUnion₂.mp l
    obtain ⟨g,z⟩ := Finset.mem_filter.mp k
    exact y _ g z w
  have r : IsClosed S := by
    rw [e]
    exact isClosed_biUnion_finset fun j d ↦ b j (Finset.mem_filter.mp d).1
  have v : IsClosed (V ∪ ⋃ j ∈ K, A j) :=
    a.union (isClosed_biUnion_finset fun j d ↦ b j (Finset.mem_filter.mp d).1)
  have u : U ⊆ S ∪ (V ∪ ⋃ j ∈ K, A j) := by
    intro z l
    rcases h l with d|d
    · exact Or.inr (Or.inl d)
    obtain ⟨j,k,w⟩ := mem_iUnion₂.mp d
    by_cases f : (A j ∩ S).Nonempty
    · exact Or.inl (y _ k f w)
    exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨k,f⟩,w⟩))
  obtain ⟨z,_,g,k⟩ := isPreconnected_closed_iff.mp t _ _ r v u ⟨x,x₀,x₂⟩
    (m.mono (inter_subset_inter_right _ subset_union_left))
  rcases k with k|k
  · exact ⟨z,k,g⟩
  obtain ⟨j,k,w⟩ := mem_iUnion₂.mp k
  exact ((Finset.mem_filter.mp k).2 ⟨z,w,g⟩).elim

end Overlap

namespace Overlap

variable {ι : Type*} {A C : ι → Set ℂ} {U : Set ℂ} {I : Finset ι}

/-- A connected subset meeting a first closed piece stays in its
enlargement. No bound on the number of pieces is assumed. -/
public theorem union {γ : Type*} [LinearOrder γ] {d : ι → γ} {I : Finset ι} {U : Set ℂ} {i : ι}
    (b : ∀ j ∈ I, IsClosed (A j)) (p : ∀ j ∈ I, IsPreconnected (A j))
    (q : ∀ j ∈ I, A j ⊆ C j)
    (g : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → d i ≤ d j → (A i ∩ C j).Nonempty → C j ⊆ C i)
    (t : IsPreconnected U) (h : U ⊆ ⋃ j ∈ I, A j) (l : i ∈ I) (s : ∀ j ∈ I, d i ≤ d j)
    (m : (U ∩ A i).Nonempty) : U ⊆ C i := by
  classical
  intro x e
  by_cases D : x ∈ A i
  · exact q i l D
  have w : U ⊆ A i ∪ ⋃ j ∈ I.erase i, A j := by
    intro z f
    obtain ⟨j,k,y⟩ := mem_iUnion₂.mp (h f)
    by_cases Z : j = i
    · subst j
      exact Or.inl y
    exact Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨Z,k⟩,y⟩)
  obtain ⟨S,y,d₀,a,r⟩ := part t w (b _ l)
    (fun j k ↦ b _ (Finset.mem_erase.mp k).2)
    (fun j k ↦ p _ (Finset.mem_erase.mp k).2) m e D
  let J := (I.erase i).filter fun j ↦ (S ∩ A j).Nonempty
  have H : S ⊆ ⋃ j ∈ J, A j := by
    intro z f
    obtain ⟨j,k,Z⟩ := mem_iUnion₂.mp (a f)
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨k,⟨z,f,Z⟩⟩,Z⟩
  have Y : J.Nonempty := by
    obtain ⟨j,k,_⟩ := mem_iUnion₂.mp (H y)
    exact ⟨j,k⟩
  obtain ⟨j,k,o⟩ := J.exists_min_image d Y
  have K : J ⊆ I := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have E : j ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp k).1).1
  have V : S ⊆ C j := union (I:=J) (d:=d) (fun _ w ↦ b _ (K w))
    (fun _ w ↦ p _ (K w)) (fun _ w ↦ q _ (K w))
    (fun _ w _ z ↦ g _ (K w) _ (K z)) d₀ H k
    o (Finset.mem_filter.mp k).2
  exact g i l j (K k) E.symm (s _ (K k))
    (r.mono (inter_subset_inter_right _ V)) (V y)
termination_by I.card
decreasing_by
  classical
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt
    (Finset.card_erase_lt_of_mem l)

end Overlap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
