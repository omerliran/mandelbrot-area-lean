module

public import MandelbrotArea.SeedStripBasic

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# The time parameter of a seed strip
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {M K : Set ℂ} {a₀ L : ℝ} {T₀ : ℂ ≃ₜ ℂ}

/-- Inverting the maximum of the two increasing affine functions amounts to
taking the earlier of their two hitting times. -/
public theorem Positioned.time (h : Positioned M K a₀ L T₀) :
    ContinuousOn (seedTime a₀ L) (Ici 0) ∧ seedTime a₀ L 0 = 0 ∧
    seedTime a₀ L '' Ioi 0 = Ioo 0 L ∧ StrictMonoOn (seedTime a₀ L) (Ici 0) := by
  have pos (t : ℝ) (ht : 0 ≤ t) : 0 < max (a₀+t) (L⁻¹+t/2) :=
    lt_of_lt_of_le (add_pos_of_pos_of_nonneg (inv_pos.mpr h.pos) (div_nonneg ht zero_lt_two.le))
      (le_max_right _ _)
  have zero : seedTime a₀ L 0 = 0 := by simp [seedTime, max_eq_right h.far.le]
  have inc : StrictMonoOn (seedTime a₀ L) (Ici 0) := by
    intro t ht u _ htu
    have lt : max (a₀+t) (L⁻¹+t/2) < max (a₀+u) (L⁻¹+u/2) :=
      max_lt (lt_of_lt_of_le (add_lt_add_right htu a₀) (le_max_left _ _))
        (lt_of_lt_of_le (by linarith only [htu] : L⁻¹+t/2 < L⁻¹+u/2) (le_max_right _ _))
    exact sub_lt_sub_left (inv_strictAnti₀ (pos _ ht) lt) _
  refine ⟨?_, zero, ?_, inc⟩
  · have ct : Continuous (fun t : ℝ => max (a₀+t) (L⁻¹+t/2)) := by fun_prop
    exact continuousOn_const.sub (ct.continuousOn.inv₀ fun t ht => (pos _ ht).ne')
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have hp : 0 < t := ht
    exact ⟨zero.symm.trans_lt (inc (le_refl 0) hp.le hp), sub_lt_self _ (inv_pos.mpr (pos _ hp.le))⟩
  intro s hs
  let u := (L-s)⁻¹
  have d : L⁻¹ < u := inv_strictAnti₀ (sub_pos.mpr hs.2) (sub_lt_self _ hs.1)
  let t := min (u-a₀) (2*(u-L⁻¹))
  have p : 0 < t := lt_min (sub_pos.mpr (h.far.trans d)) (mul_pos zero_lt_two (sub_pos.mpr d))
  have eq : max (a₀+t) (L⁻¹+t/2) = u := by
    unfold t
    rcases le_total (u-a₀) (2*(u-L⁻¹)) with l | l
    · rw [min_eq_left l, max_eq_left (by linarith only [l])]
      ring
    · rw [min_eq_right l, max_eq_right (by linarith only [l])]
      ring
  refine ⟨t, p, ?_⟩
  rw [seedTime, eq]
  unfold u
  rw [inv_inv, sub_sub_cancel]

/-- The first affine function eventually dominates, so the translation germ
at the pole gives the exact real ray. -/
public theorem Positioned.tail (h : Positioned M K a₀ L T₀) :
    ∀ᶠ t : ℝ in atTop, seedLine a₀ L T₀ t = -(t:ℂ) := by
  have a : Tendsto (fun t : ℝ => a₀+t) atTop atTop :=
    tendsto_atTop_add_const_left atTop a₀ tendsto_id
  have b : Tendsto (fun t : ℝ => L-(a₀+t)⁻¹) atTop (𝓝 L) := by
    simpa only [Function.comp_def, sub_zero] using
      (tendsto_const_nhds (x := L)).sub (tendsto_inv_atTop_zero.comp a)
  have c := ((Complex.continuous_ofReal.tendsto L).comp b).eventually h.germ
  filter_upwards [c, eventually_ge_atTop (0:ℝ), eventually_ge_atTop (2*(L⁻¹-a₀))] with t u v w
  have l : L⁻¹+t/2 ≤ a₀+t := by linarith only [w]
  change T₀ ((L-(a₀+t)⁻¹:ℝ):ℂ) = ((L-(a₀+t)⁻¹:ℝ):ℂ) - (L:ℂ) at u
  simp only [seedLine, seedMap, undoAt, seedTime, max_eq_left v, max_eq_left l,
    Complex.ofReal_zero, zero_mul, add_zero]
  rw [u, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_add, sub_right_comm,
    sub_self, zero_sub, inv_neg, inv_inv]
  ring

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
