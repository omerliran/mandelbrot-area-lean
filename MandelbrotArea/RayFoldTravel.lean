module

public import MandelbrotArea.RayFoldBasic
import Mathlib.Analysis.Convex.Basic

/-!
# Travel along a fixed side of the strip

Interpolate from each row to its capped radius. Positive rows travel
only through positive radii, while the initial row stays fixed.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

public theorem side_travel {L δ : ℝ} (p : 0 < δ) (q : δ < L) (R : Row L → ℂ)
    (c : Continuous R) (t : I) :
    ∃ B : C(Ico (0:ℝ) L,C(I,ℂ)), (∀ s, B s 0 = R (s,t)) ∧
      (∀ s, ∀ r : Ico (0:ℝ) L, r.val = min s.val δ → B s 1 = R (r,t)) ∧
      (∀ s, ∀ u, ∃ r : Ico (0:ℝ) L, B s u = R (r,t) ∧ (r.val = 0 ↔ s.val = 0)) := by
  let f (z : Row L) := (1 - z.2.val) * z.1.val + z.2.val * min z.1.val δ
  have sub (z : Row L) : f z ∈ Ico 0 L :=
    convex_Ico (𝕜 := ℝ) 0 L z.1.property
      ⟨le_min z.1.property.1 p.le,(min_le_right _ _).trans_lt q⟩
      (sub_nonneg.mpr z.2.property.2) z.2.property.1 (sub_add_cancel _ _)
  let r (z : Row L) : Ico (0:ℝ) L := ⟨f z,sub z⟩
  have cont : Continuous r := by unfold r f; fun_prop
  let B : C(Row L,ℂ) := ⟨fun z ↦ R (r z,t),c.comp (cont.prodMk continuous_const)⟩
  refine ⟨B.curry,?_,?_,?_⟩
  · intro s
    have e : r (s,0) = s := Subtype.ext (by simp [r,f])
    change R (r (s,0),t) = _
    rw [e]
  · intro s a ha
    have e : r (s,1) = a := Subtype.ext (by simp [r,f,ha])
    change R (r (s,1),t) = _
    rw [e]
  intro s u
  refine ⟨r (s,u),rfl,?_⟩
  rcases s.property.1.eq_or_lt with e|d
  · simp [r,f,e.symm,min_eq_left p.le]
  have positive : f (s,u) ∈ Ioo 0 L :=
    convex_Ioo (𝕜 := ℝ) 0 L ⟨d,s.property.2⟩
      ⟨lt_min d p,(min_le_right _ _).trans_lt q⟩
      (sub_nonneg.mpr u.property.2) u.property.1 (sub_add_cancel _ _)
  exact iff_of_false positive.1.ne' d.ne'

public theorem reverse_family {J : Type} [TopologicalSpace J] (B : C(J,C(I,ℂ))) :
    ∃ D : C(J,C(I,ℂ)), ∀ s u, D s u = B s (unitInterval.symm u) := by
  let D : C(J × I,ℂ) := ⟨fun z ↦ B z.1 (unitInterval.symm z.2),
    continuous_eval.comp ((B.continuous.comp continuous_fst).prodMk
      (unitInterval.continuous_symm.comp continuous_snd))⟩
  exact ⟨D.curry,fun _ _ ↦ rfl⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
