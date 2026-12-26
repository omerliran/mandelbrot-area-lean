module

public import MandelbrotArea.RimLiftBasic

/-!
# A single lifted end on a short initial interval

Continuity at zero is used only for the projected physical path.
The lift stays in one low band on the open interval.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {i : Idx} {r : ℝ}
  {G Q : ℂ → ℂ} {η : C(I,ℂ)} {v : I → ℂ}

public theorem RimLift.start_below (h : RimLift S Q G η v) (c : Continuous Q)
    (u : Q (η 0) ∈ S.island i) (p : 0 < r) (q : r ≤ 1/2) :
    ∃ X : Side S, X.atLabel i ∧ ∃ t : I, 0 < t ∧ MapsTo v (Ioo 0 t) (X.lowBand r) := by
  have o := S.pool_open i p (q.trans (half_lt_self one_pos).le)
  have n : (Q ∘ η) ⁻¹' S.pool i r ∈ 𝓝 (0:I) :=
    (o.preimage (c.comp η.continuous)).mem_nhds (S.island_pool i r u)
  obtain ⟨t,a,k⟩ := exists_Ico_subset_of_mem_nhds' n (show (0:I) < 1 from zero_lt_one)
  have sub : Ioo (0:I) t ⊆ Ioo 0 1 := Ioo_subset_Ioo_right a.2
  have m := h.inside.mono_left sub
  have over : MapsTo (S.proj ∘ v) (Ioo 0 t) (S.pool i r) := by
    intro s b
    rw [comp_apply,h.project (sub b)]
    exact k ⟨b.1.le,b.2⟩
  obtain ⟨s,b⟩ := nonempty_Ioo.mpr a.1
  obtain ⟨X,l,e⟩ := S.pool_lift i q (m b) (over b)
  exact ⟨X,l,t,a.1,X.stays q isPreconnected_Ioo (h.cont.mono sub) m over b e⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
