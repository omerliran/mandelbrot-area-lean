module

public import MandelbrotArea.SurgeryNoExit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Lifting a connected terminal target up to a parameter boundary
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Terminal

variable {K T W D : Set ℂ} {q : ℕ} {η : ℝ}


public lemma component_meets {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {Z : Set X} {x : X} (b : IsClosed Z)
    (h : ∀ H : Set X, IsClopen H → x ∈ H → (Z ∩ H).Nonempty) :
    (Z ∩ connectedComponent x).Nonempty := by
  rw [connectedComponent_eq_iInter_isClopen]
  refine b.isCompact.inter_iInter_nonempty _ (fun i ↦ i.2.1.isClosed) ?_
  intro t
  exact h _ (isClopen_biInter_finset fun i _ ↦ i.2.1) (mem_iInter₂.mpr fun i _ ↦ i.2.2)

public lemma source (p : IsCompact K) (m : c ∈ K) (b : IsClosed W)
    (h : ∀ H : Set ℂ, IsOpen H → c ∈ H → IsCompact (K ∩ H) →
      (W ∩ (K ∩ H)).Nonempty) :
    ∃ E, IsCompact E ∧ IsPreconnected E ∧ c ∈ E ∧ E ⊆ K ∧ (W ∩ E).Nonempty := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp p
  let y : K := ⟨c,m⟩
  refine ⟨_,isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
    ⟨y,mem_connectedComponent,rfl⟩,Subtype.coe_image_subset _ _,?_⟩
  have t : (Subtype.val ⁻¹' W ∩ connectedComponent y).Nonempty := by
    refine component_meets (b.preimage continuous_subtype_val) ?_
    intro A e j
    obtain ⟨H,o,rfl⟩ := isOpen_induced_iff.mp e.isOpen
    have v := e.isClosed.isCompact.image continuous_subtype_val
    rw [Subtype.image_preimage_coe] at v
    obtain ⟨z,u,k,l⟩ := h _ o j v
    exact ⟨⟨z,k⟩,u,l⟩
  obtain ⟨z,u,d⟩ := t
  exact ⟨_,u,_,d,rfl⟩

/-- Lift in the component of c. If the prescribed terminal value is
never attained there, the lift must meet the parameter frontier. -/
public theorem lift (u : IsOpen U) (p : IsCompact (closure U)) (m : c ∈ U)
    (b : IsClosed T) (g : IsPreconnected T) (j : f c ∈ T) (v : y ∈ T)
    (d : Continuous f) (o : IsOpenMap f) :
    ∃ E, IsCompact E ∧ IsPreconnected E ∧ c ∈ E ∧ E ⊆ closure U ∧ MapsTo f E T ∧
      ∃ x ∈ E, f x = y ∨ x ∈ frontier U := by
  let K := closure U ∩ f ⁻¹' T
  let B := f ⁻¹' {y} ∪ frontier U
  have k : c ∈ K := ⟨subset_closure m,j⟩
  have r : IsCompact K := p.inter_right (b.preimage d)
  have l : IsClosed B := (isClosed_singleton.preimage d).union isClosed_frontier
  suffices h : ∀ H : Set ℂ, IsOpen H → c ∈ H → IsCompact (K ∩ H) →
      (B ∩ (K ∩ H)).Nonempty by
    obtain ⟨E,a,t,e,k,x,b,h⟩ := source r k l h
    exact ⟨E,a,t,e,fun _ z ↦ (k z).1,fun _ z ↦ (k z).2,x,h,b⟩
  intro H i n a
  by_cases w : ∃ x ∈ K ∩ H, x ∈ frontier U
  · obtain ⟨x,t,h⟩ := w
    exact ⟨x,Or.inr h,t⟩
  have t : T ⊆ f '' (K ∩ H) := by
    have s : T ⊆ f '' (U ∩ H) ∪ (f '' (K ∩ H))ᶜ := by
      intro x _
      refine or_iff_not_imp_right.mpr fun no ↦ ?_
      obtain ⟨z,j,rfl⟩ := not_not.mp no
      exact ⟨z,⟨by by_contra d; exact w ⟨z,j,j.1.1,by rwa [u.interior_eq]⟩,j.2⟩,rfl⟩
    intro x t
    by_contra h
    obtain ⟨_,a,⟨z,⟨e,b⟩,rfl⟩,v⟩ := g _ _ (o _ (u.inter i))
      (a.image d).isClosed.isOpen_compl s ⟨_,j,c,⟨m,n⟩,rfl⟩ ⟨x,t,h⟩
    exact v ⟨z,⟨⟨subset_closure e,a⟩,b⟩,rfl⟩
  obtain ⟨z,a,rfl⟩ := t v
  exact ⟨z,Or.inl rfl,a⟩

end Terminal

end
end MandelbrotArea.Periods.Surgery
