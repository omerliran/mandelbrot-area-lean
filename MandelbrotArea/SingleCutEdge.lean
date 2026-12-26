module

public import MandelbrotArea.SingleCutBasic

/-!
# An edge off zero misses the full inverse cut
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m j : ℕ} {x a c : ℂ} {P : ℂ ≃ₜ ℂ} {β : ℕ → C(ℝ,ℂ)}

/-- Lift a late avoidance witness keeping both endpoints fixed. An intersection
with the start of the ray would project to a mark, so it could occur only at
an endpoint, where the critical fiber is excluded. -/
public theorem Rays.edge_cut (v : Rays m x P β) (w : Cycles m x P) (p : 0 < m)
    (u : webGraph m x P β (j+1) a c) (i : a ≠ 0) (l : c ≠ 0) :
    ∀ᶠ n in atTop, β (n+j) 0 = P x →
      JoinedIn {z | (P ∘ quad x) z ∉ β (n+j) '' Ici 0} a c := by
  obtain ⟨_, γ, ga, gc, lateγ⟩ := u
  filter_upwards [lateγ.2] with n hn
  intro base
  obtain ⟨η, d, off⟩ := hn
  have hor := d.horizontal lateγ.1
  obtain ⟨ξ, same, proj⟩ := w.lift_iterate p (j+1) d
  have xa := same.zero.trans ga
  have xc := same.one.trans gc
  refine ⟨⟨ξ, xa, xc⟩, ?_⟩
  rintro t ⟨s, hs, hit⟩
  change β (n+j) s = (P ∘ quad x) (ξ t) at hit
  have eq : η t = β n s := by
    rw [← proj, project_iterate, iterate_succ_apply, ← hit, v.project n j hs]
  rcases eq_or_lt_of_le (show 0 ≤ s from hs) with rfl | pos
  · have z : ξ t = 0 := (pushed_zero x P _).mp (hit.symm.trans base)
    have left : t ≠ 0 := by rintro rfl; exact i (xa.symm.trans z)
    have right : t ≠ 1 := by rintro rfl; exact l (xc.symm.trans z)
    apply d.right.2.2 t left right
    rw [eq]
    exact (v.marked n).start
  by_cases left : t = 0
  · subst t
    exact (v.marked n).avoid s pos (eq ▸ hor.1)
  by_cases right : t = 1
  · subst t
    exact (v.marked n).avoid s pos (eq ▸ hor.2.1)
  exact off t left right ⟨s, pos, eq.symm⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
