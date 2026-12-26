module

public import MandelbrotArea.SeedStripBasic
import MandelbrotArea.RayStripAxis
import MandelbrotArea.SeedStripMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A bypass at the seed mark

A V in the two-sided seed coordinates crosses the horizontal axis
only on its negative side. Shrinking it to the origin gives a continuous
family avoiding the whole positive ray at every positive radius.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {M K : Set ℂ} {a₀ L r : ℝ} {T₀ : ℂ ≃ₜ ℂ} {α : C(ℝ,ℂ)}

private def detour (r : ℝ) (t : I) : ℝ × ℝ :=
  (r * (2 * |2*t.val-1| - 1), r * (2*t.val-1))

private lemma detour_box (p : 0 ≤ r) (q : r < L) (t : I) :
    |(detour r t).1| < L ∧ |(detour r t).2| < L := by
  have u : |2*t.val-1| ≤ 1 := abs_le.mpr ⟨by linarith only [t.property.1],
    by linarith only [t.property.2]⟩
  have a : |2 * |2*t.val-1| - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [abs_nonneg (2*t.val-1)],by linarith only [u]⟩
  simp only [detour,abs_mul,abs_of_nonneg p]
  exact ⟨(mul_le_of_le_one_right p a).trans_lt q,(mul_le_of_le_one_right p u).trans_lt q⟩

private lemma detour_off (p : 0 < r) (t : I) {s : ℝ} (q : 0 ≤ s) :
    detour r t ≠ (s,0) := by
  intro e
  have y : r * (2*t.val-1) = 0 := congrArg Prod.snd e
  have z := (mul_eq_zero.mp y).resolve_left p.ne'
  have x : -r = s := by simpa [detour,z] using congrArg Prod.fst e
  exact (neg_lt_zero.mpr p).not_ge (x.symm ▸ q)

public theorem Positioned.bypass (h : Positioned M K a₀ L T₀)
    (c : RayChart M α L (seedMap a₀ T₀)) :
    ∃ ε, 0 < ε ∧ ε < L ∧ ∃ B₀, Bypass M α (seedMap a₀ T₀) ε B₀ := by
  obtain ⟨ε,p,q⟩ := exists_between h.pos
  let V (z : Icc (0:ℝ) ε × I) := detour z.1.val z.2
  have cont : Continuous V := by unfold V detour; fun_prop
  have sub (z : Icc (0:ℝ) ε × I) : V z ≠ (L,0) := by
    have d := (detour_box z.1.property.1 (z.1.property.2.trans_lt q) z.2).1
    exact fun e ↦ (lt_of_le_of_lt (le_abs_self _) d).ne (congrArg Prod.fst e)
  let F : C(Icc (0:ℝ) ε × I,ℂ) := ⟨seedMap a₀ T₀ ∘ V,h.cont.comp_continuous cont sub⟩
  refine ⟨ε,p,q,F.curry,?_,?_,?_,?_⟩
  · intro r
    change seedMap a₀ T₀ (detour r.val 0) = _
    norm_num [detour]
  · intro r
    change seedMap a₀ T₀ (detour r.val 1) = _
    norm_num [detour]
  · intro r e t
    change seedMap a₀ T₀ (detour r.val t) = _
    simp [detour,e,c.start]
  intro r d t
  obtain ⟨u,v⟩ := detour_box r.property.1 (r.property.2.trans_lt q) t
  refine ⟨h.clear _ (detour_off d t le_rfl) u v,?_⟩
  rw [c.axes]
  rintro ⟨s,hs,e⟩
  exact detour_off d t hs.1.le (seed_inj a₀ T₀ e.symm)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
