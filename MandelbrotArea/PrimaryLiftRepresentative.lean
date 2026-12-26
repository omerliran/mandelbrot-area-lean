module

public import MandelbrotArea.PrimaryLiftMarked
import MandelbrotArea.PrimaryLiftSquare
import MandelbrotArea.PrimaryLiftSame
import MandelbrotArea.PrimaryLiftLabel

/-!
# Lifting a prescribed representative of the projected class

Undo the push and the translation to lift the homotopy through squaring.
Every label projects to another label, so the lifted homotopy still
avoids the marks on the open part of the path.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {c : ℂ} {s : ℝ} {ψ φ : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {P : ℂ ≃ₜ ℂ}

/-- Change the upstairs representative within its marked homotopy class
so that the projection agrees with the requested path at every time. -/
public lemma Tower.representative (h : Tower b m c ψ φ s G) (p : 0 < m)
    (a : Push m c (interior (piece m c ψ φ s G 0 0)) P)
    (v : Same (labels m c) (projectPath c P γ) η) :
    ∃ ξ, Same (labels m c) γ ξ ∧ projectPath c P ξ = η := by
  have critical : P c ∈ labels m c := by
    have k := h.cycle a (Nat.zero_le m)
    rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ p)] at k
    exact ⟨1,p,by simpa [quad] using k.symm⟩
  obtain ⟨F,t,start,finish,left,right,miss⟩ := v.square
  let f (z : I × I) := P.symm (F z) - c
  have cf : Continuous f := (P.symm.continuous.comp t).sub continuous_const
  have undo (w : ℂ) : P.symm (P (quad c w)) - c = w^2 := by
    rw [P.symm_apply_apply,quad,add_sub_cancel_right]
  have free (z : I × I) (l : z.2 ≠ 0) (r : z.2 ≠ 1) : f z ≠ 0 := by
    intro e
    apply miss z l r
    have d : F z = P c := (P.apply_symm_apply (F z)).symm.trans (congrArg P (sub_eq_zero.mp e))
    rw [d]
    exact critical
  obtain ⟨H,cont,sq,base,x,y⟩ := boundary_lift (γ:=γ) f cf
    (fun u ↦ by unfold f; rw [start]; exact undo _)
    (fun u ↦ by unfold f; rw [left]; exact undo _)
    (fun u ↦ by unfold f; rw [right]; exact undo _) free
  have proj (z : I × I) : P (quad c (H z)) = F z := by
    rw [quad,sq]
    unfold f
    rw [sub_add_cancel,P.apply_symm_apply]
  let ξ : C(I,ℂ) := ⟨fun u ↦ H (1,u),cont.comp (continuous_const.prodMk continuous_id')⟩
  refine ⟨ξ,same_square H cont base (fun _ ↦ rfl) x y ?_,
    ContinuousMap.ext (fun u ↦ (proj (1,u)).trans (finish u))⟩
  rintro z l r ⟨i,q,e⟩
  apply miss z l r
  refine ⟨(i+1)%(m+1),Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m)),?_⟩
  rw [← h.cycle a q,e,proj]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
