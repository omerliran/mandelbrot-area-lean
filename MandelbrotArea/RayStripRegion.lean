module

public import MandelbrotArea.RayStripBasic
import Mathlib.Analysis.Complex.Basic

/-!
# Openness and escape for a lifted strip
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {x : ℂ} {L : ℝ} {P : ℂ ≃ₜ ℂ} {M : Set ℂ}
  {α : C(ℝ,ℂ)} {C₀ C₁ : ℝ × ℝ → ℂ}

/-- Near a lifted point the two signs can be separated, since the critical
value is a mark and hence outside the open strip. -/
public theorem RayChart.lift_region (h : RayChart (labels m x) α L C₀)
    (w : Cycles m x P) (p : 0 < m)
    (v : ContinuousOn C₁ (insert (0,0) (band L)))
    (e : ∀ y ∈ insert (0,0) (band L), (P ∘ quad x) (C₁ y) = C₀ y) :
    ∀ W ⊆ band L, IsOpen W → IsOpen (C₁ '' W) := by
  have crit : (P ∘ quad x) 0 ∈ labels m x := by
    refine ⟨1, p, ?_⟩
    simpa only [iterate_zero_apply, Nat.mod_eq_of_lt (show 0+1 < m+1 by omega),
      comp_apply] using (w.cycle 0 (Nat.zero_le m)).symm
  have cq : Continuous (quad x) := (continuous_id.pow 2).add continuous_const
  intro W sub op
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨y, hy, rfl⟩
  have eq := e y (mem_insert_of_mem _ (sub hy))
  have ne : C₁ y ≠ -C₁ y := by
    intro q
    rw [neg_eq_self.mp q.symm] at eq
    exact h.free (sub hy) (eq ▸ crit)
  obtain ⟨S, T, os, ot, sy, ty, apart⟩ := t2_separation ne
  let D := W ∩ C₁ ⁻¹' S
  have od : IsOpen D :=
    (v.mono (sub.trans (subset_insert _ _))).isOpen_inter_preimage op os
  have img := h.region D (inter_subset_left.trans sub) od
  have pre := img.preimage (P.continuous.comp cq)
  have mem : (P ∘ quad x) (C₁ y) ∈ C₀ '' D := ⟨y, ⟨hy, sy⟩, eq.symm⟩
  filter_upwards [pre.mem_nhds mem, (ot.preimage continuous_neg).mem_nhds ty] with z hz nz
  obtain ⟨u, ⟨hu, su⟩, eu⟩ := hz
  have same := (e u (mem_insert_of_mem _ (sub hu))).trans eu
  have sq : C₁ u ^ 2 = z ^ 2 := add_right_cancel (P.injective same)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with q | q
  · exact ⟨u, hu, q⟩
  · have sb : C₁ u ∈ S := su
    rw [q] at sb
    exact (Set.disjoint_left.mp apart sb nz).elim

/-- A bounded lifted point would have bounded projection, even for an
arbitrary plane homeomorphism following the quadratic. -/
public theorem RayChart.lift_escape (h : RayChart M α L C₀)
    (e : ∀ y ∈ insert (0,0) (band L), (P ∘ quad x) (C₁ y) = C₀ y) :
    Tendsto (fun z => ‖C₁ z‖) (𝓝[band L] (L,0)) atTop := by
  have cq : Continuous (quad x) := (continuous_id.pow 2).add continuous_const
  refine tendsto_atTop.mpr fun r ↦ ?_
  obtain ⟨R, bound⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (P.continuous.comp cq).continuousOn
  filter_upwards [self_mem_nhdsWithin, h.escape.eventually_gt_atTop R] with z hz gt
  apply le_of_not_gt
  intro bad
  have b := bound (C₁ z) (mem_closedBall.mpr (by simpa only [dist_zero_right] using bad.le))
  rw [e z (mem_insert_of_mem _ hz)] at b
  exact gt.not_ge b

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
