module

public import MandelbrotArea.SingleCutBasic
import MandelbrotArea.LateAccessSquare
import MandelbrotArea.SlitFoldReverse

/-!
# Lifting edges from a prescribed initial vertex
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m j : ℕ} {x a c : ℂ} {γ : C(I,ℂ)} {P : ℂ ≃ₜ ℂ} {β : ℕ → C(ℝ,ℂ)}

private lemma lift_regular_end (init : (P ∘ quad x) a = γ 0)
    (valid : ∀ t : I, t ≠ 0 → γ t ≠ P x) :
    ∃ η : C(I,ℂ), η 0 = a ∧ projectPath x P η = γ := by
  let g : C(ℝ,ℂ) := ⟨fun t => P.symm (γ (projIcc 0 1 zero_le_one t)) - x,
    (P.symm.continuous.comp (γ.continuous.comp continuous_projIcc)).sub continuous_const⟩
  have away (t : ℝ) (ht : 0 < t) : g t ≠ 0 := by
    intro h
    have e : P.symm (γ (projIcc 0 1 zero_le_one t)) = x := sub_eq_zero.mp h
    apply valid _ (mt projIcc_eq_zero.mp (not_le.mpr ht))
    rw [← e,P.apply_symm_apply]
  have start : a^2 = g 0 := by
    change a^2 = P.symm (γ (projIcc 0 1 zero_le_one 0)) - x
    rw [projIcc_eq_zero.mpr le_rfl,← init,comp_apply,P.symm_apply_apply,quad,add_sub_cancel_right]
  obtain ⟨b,eq,sq⟩ := ray_root away start
  let η : C(I,ℂ) := ⟨fun t => b t.val,b.continuous.comp continuous_subtype_val⟩
  refine ⟨η,eq,ContinuousMap.ext fun t => ?_⟩
  change P (quad x (b t.val)) = γ t
  rw [quad,sq _ t.property.1]
  simp [g,projIcc_val]

/-- If the terminal vertex is critical, lift in the opposite direction
and choose the sign that matches the prescribed vertex. -/
private lemma lift_distinct (init : (P ∘ quad x) a = γ 0) (d : γ 0 ≠ γ 1)
    (free : ∀ t : I, t ≠ 0 → t ≠ 1 → γ t ≠ P x) :
    ∃ η : C(I,ℂ), η 0 = a ∧ projectPath x P η = γ := by
  by_cases stop : γ 1 = P x
  · have st : (P ∘ quad x) 0 = reverseMarks γ 0 := by
      simpa [reverseMarks,stop] using (pushed_zero x P 0).mpr rfl
    have valid (t : I) (l : t ≠ 0) : reverseMarks γ t ≠ P x := by
      rcases eq_or_ne t 1 with rfl|n
      · simpa [reverseMarks,stop] using d
      exact free (unitInterval.symm t) (mt unitInterval.symm_eq_zero.mp n)
        (mt unitInterval.symm_eq_one.mp l)
    obtain ⟨ρ,_,e⟩ := lift_regular_end st valid
    let τ := reverseMarks ρ
    have proj (t : I) : (P ∘ quad x) (τ t) = γ t := by
      have he : (P ∘ quad x) (ρ (unitInterval.symm t)) =
          γ (unitInterval.symm (unitInterval.symm t)) :=
        DFunLike.congr_fun e (unitInterval.symm t)
      simpa [τ,reverseMarks] using he
    have sq : a^2 = (τ 0)^2 := add_right_cancel (P.injective (init.trans (proj 0).symm))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with f|f
    · exact ⟨τ,f.symm,ContinuousMap.ext proj⟩
    refine ⟨⟨fun t => -τ t,τ.continuous.neg⟩,f.symm,ContinuousMap.ext fun t => ?_⟩
    change P (quad x (-τ t)) = γ t
    simpa only [comp_apply,quad,neg_sq] using proj t
  apply lift_regular_end init
  intro t l
  rcases eq_or_ne t 1 with rfl|n
  · exact stop
  exact free t l n

/-- The projected open edge avoids all labels. Invariance of the labels
keeps the critical value out of its interior at any depth. -/
public theorem webGraph.lift (w : Cycles m x P)
    (v : webGraph m x P β j ((P ∘ quad x) a) c) :
    ∃ z, webGraph m x P β (j+1) a z ∧ (P ∘ quad x) z = c := by
  obtain ⟨d,γ,s,t,y⟩ := v
  have critical : P x ∈ labels m x := by
    rw [← (pushed_zero x P 0).mpr rfl]
    exact w.maps ⟨0,Nat.zero_le m,rfl⟩
  have free (u : I) (l : u ≠ 0) (r : u ≠ 1) : γ u ≠ P x := by
    intro eq
    apply y.1.2.2.2.2 u l r
    rw [project_iterate,eq]
    exact w.maps.iterate j critical
  obtain ⟨η,start,proj⟩ := lift_distinct s.symm (by rwa [s,t]) free
  have ez : (P ∘ quad x) (η 1) = c := (DFunLike.congr_fun proj 1).trans t
  have ne : a ≠ η 1 := fun e => d ((congrArg (P ∘ quad x) e).trans ez)
  refine ⟨η 1,⟨ne,η,start,rfl,?_⟩,ez⟩
  rw [iterate_succ_apply,proj]
  exact y

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
