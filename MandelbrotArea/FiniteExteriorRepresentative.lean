module

public import MandelbrotArea.FiniteExteriorRaw
import MandelbrotArea.PrimaryLiftSquare
import MandelbrotArea.PrimaryLiftSame

/-!
# Changing representatives before and after filling extra marks

Lifting the homotopy keeps the open path off the full inverse marked set.
When taking the primary class one can then forget the extra marks.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {γ η ξ : C(I,ℂ)}

/-- If the critical value is marked, the prescribed homotopy lifts
relative to every inverse mark, including those on the extra sheets. -/
private theorem lift_before_filling {M : Set ℂ} (critical : P x ∈ M)
    (v : Same M (projectPath x P γ) η) :
    ∃ ξ, Same ((P ∘ quad x) ⁻¹' M) γ ξ ∧ projectPath x P ξ = η := by
  obtain ⟨F,t,start,finish,left,right,miss⟩ := v.square
  let f (z : I × I) := P.symm (F z) - x
  have cf : Continuous f := (P.symm.continuous.comp t).sub continuous_const
  have undo (w : ℂ) : P.symm (P (quad x w)) - x = w^2 := by
    rw [P.symm_apply_apply,quad,add_sub_cancel_right]
  have free (z : I × I) (l : z.2 ≠ 0) (r : z.2 ≠ 1) : f z ≠ 0 := by
    unfold f
    rw [sub_ne_zero,Ne,P.symm_apply_eq]
    exact fun e ↦ miss z l r (e.symm ▸ critical)
  obtain ⟨H,cont,sq,base,a,b⟩ := boundary_lift (γ:=γ) f cf
    (fun u ↦ by unfold f; rw [start]; exact undo _)
    (fun u ↦ by unfold f; rw [left]; exact undo _)
    (fun u ↦ by unfold f; rw [right]; exact undo _) free
  have proj (z : I × I) : P (quad x (H z)) = F z := by
    rw [quad,sq]
    unfold f
    rw [sub_add_cancel,P.apply_symm_apply]
  let ξ : C(I,ℂ) := ⟨fun u ↦ H (1,u),cont.comp (continuous_const.prodMk continuous_id')⟩
  refine ⟨ξ,same_square H cont base (fun _ ↦ rfl) a b ?_,
    ContinuousMap.ext (fun u ↦ (proj (1,u)).trans (finish u))⟩
  intro z l r
  rw [mem_preimage,comp_apply,proj]
  exact miss z l r

/-- Realize a specified projection while retaining all inverse marks. -/
public theorem Cycles.representative (h : Cycles m x P) (p : 0 < m)
    (v : Same (labels m x) (projectPath x P γ) η) :
    ∃ ξ, Same ((P ∘ quad x) ⁻¹' labels m x) γ ξ ∧ projectPath x P ξ = η := by
  have k := h.cycle 0 (Nat.zero_le m)
  rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ p)] at k
  exact lift_before_filling ⟨1,p,by simpa [quad] using k.symm⟩ v

/-- Every chosen representative downstairs realizes the same primary
pull after forgetting the extra marks upstairs. -/
public theorem Cycles.realize (h : Cycles m x P) (p : 0 < m)
    (w : Primary m x P γ η) (q : Same (labels m x) γ ξ) :
    ∃ ζ, Same (labels m x) η ζ ∧ projectPath x P ζ = ξ := by
  obtain ⟨ρ,a,d⟩ := w.lift
  obtain ⟨ζ,k,e⟩ := h.representative p (d.trans q)
  refine ⟨ζ,a.symm.trans (JoinedIn.mono k ?_),e⟩
  rintro β ⟨start,finish,miss⟩
  refine ⟨start,finish,?_⟩
  rintro t l r ⟨i,s,j⟩
  apply miss t l r
  rw [mem_preimage,comp_apply,← j,h.cycle i s]
  exact ⟨_,Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m)),rfl⟩

/-- Applying the closing map pointwise along a path. -/
public theorem project_iterate (x : ℂ) (P : ℂ ≃ₜ ℂ) (j : ℕ) (γ : C(I,ℂ)) (t : I) :
    ((projectPath x P)^[j] γ) t = (P ∘ quad x)^[j] (γ t) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply' (P ∘ quad x),← ih]
    rfl

/-- An arbitrary finite iterate remembers every inverse mark during
the homotopy. The endpoints may be additional inverse marks. -/
public theorem Cycles.lift_iterate (h : Cycles m x P) (p : 0 < m) (j : ℕ)
    (v : Same (labels m x) ((projectPath x P)^[j] γ) η) :
    ∃ ξ, Same ((P ∘ quad x)^[j] ⁻¹' labels m x) γ ξ ∧ (projectPath x P)^[j] ξ = η := by
  induction j generalizing γ with
  | zero => exact ⟨η,v,rfl⟩
  | succ j ih =>
    rw [iterate_succ_apply] at v
    obtain ⟨ρ,u,d⟩ := ih v
    have a : P x ∈ labels m x := by
      have k := h.cycle 0 (Nat.zero_le m)
      rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ p)] at k
      exact ⟨1,p,by simpa [quad] using k.symm⟩
    obtain ⟨ξ,e,t⟩ := lift_before_filling (γ:=γ) (η:=ρ)
      (show P x ∈ (P ∘ quad x)^[j] ⁻¹' labels m x from h.maps.iterate j a) u
    refine ⟨ξ,?_,?_⟩
    · rw [iterate_succ,preimage_comp]
      exact e
    · rw [iterate_succ_apply,t,d]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
