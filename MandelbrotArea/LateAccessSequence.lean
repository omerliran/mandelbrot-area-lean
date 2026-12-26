module

public import MandelbrotArea.LateAccessBasic
import MandelbrotArea.LateAccessSquare

/-!
# Choosing coherent inverse rays

The marked predecessor is obtained by the remaining steps around the
cycle. A square root through this predecessor determines a single lift
on the nonnegative half-line, and every positive time still avoids the
marks. Iterating a choice of this lift keeps the prescribed seed.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {a₁ : C(ℝ,ℂ)}

public theorem Cycles.rays (h : Cycles m x P) (p : 0 < m)
    (v : FromMark (labels m x) a₁) (s : ∀ᶠ t : ℝ in atTop, a₁ t = -(t:ℂ)) :
    ∃ β : ℕ → C(ℝ,ℂ), Rays m x P β ∧ β 0 = a₁ := by
  have critical : P x ∈ labels m x := by
    have k := h.cycle 0 (Nat.zero_le m)
    rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ p)] at k
    exact ⟨1,p,by simpa [quad] using k.symm⟩
  let A := {a : C(ℝ,ℂ) // FromMark (labels m x) a}
  have lift (a : A) : ∃ b : A, ∀ t : ℝ, 0 ≤ t → P (quad x (b.val t)) = a.val t := by
    let z := (P ∘ quad x)^[m] (a.val 0)
    have start : z ∈ labels m x := h.maps.iterate m a.property.start
    have pred : P (quad x z) = a.val 0 := by
      simpa only [iterate_succ_apply',comp_apply,z] using h.period a.property.start
    let g : C(ℝ,ℂ) := ⟨fun t ↦ P.symm (a.val t) - x,
      (P.symm.continuous.comp a.val.continuous).sub continuous_const⟩
    have at_zero : z^2 = g 0 := by
      change z^2 = P.symm (a.val 0) - x
      rw [← pred,P.symm_apply_apply,quad,add_sub_cancel_right]
    have away (t : ℝ) (u : 0 < t) : g t ≠ 0 := by
      change P.symm (a.val t) - x ≠ 0
      rw [sub_ne_zero,Ne,P.symm_apply_eq]
      exact fun e ↦ a.property.avoid t u (e.symm ▸ critical)
    obtain ⟨b,eq,sq⟩ := ray_root away at_zero
    have proj (t : ℝ) (u : 0 ≤ t) : P (quad x (b t)) = a.val t := by
      rw [quad,sq t u]
      change P (P.symm (a.val t) - x + x) = a.val t
      rw [sub_add_cancel,P.apply_symm_apply]
    refine ⟨⟨b,eq.symm ▸ start,?_⟩,proj⟩
    intro t u k
    apply a.property.avoid t u
    rw [← proj t u.le]
    exact h.maps k
  choose f project using lift
  let seed : A := ⟨a₁,v⟩
  refine ⟨fun n ↦ (f^[n] seed).val,⟨fun n ↦ (f^[n] seed).property,?_,s⟩,rfl⟩
  intro n t u
  rw [iterate_succ_apply']
  exact project _ t u

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
