module

public import KB.PhaseAddress
public import MLC.NoTwins
public import TauCeti.Topology.Compactness.Compact

/-!
# A backward square root up to the first zero

We cap the continuation radius at the radius of the preceding disk.
A strict decrease provides an actual zero of the radicand in the older
open disk. The choice of square root is fixed at the base parameter.
-/

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

theorem first_zero_radius {c : ℂ} {R : ℝ} (hR : 0 < R)
    {q : ℂ → ℂ} (hq : ContinuousOn q (ball c R)) (hn : q c ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ (∀ u ∈ ball c r, q u ≠ 0) ∧
      (r < R → ∃ u ∈ sphere c r, q u = 0) := by
  by_cases h : ∀ u ∈ ball c R, q u ≠ 0
  · exact ⟨R, hR, le_rfl, h, fun he => (lt_irrefl _ he).elim⟩
  push Not at h
  obtain ⟨v, hv, he⟩ := h
  let S := closedBall c (dist v c) ∩ q ⁻¹' {0}
  have hc : IsCompact S := (isCompact_closedBall _ _).inter_preimage
    (hq.mono (closedBall_subset_ball (mem_ball.mp hv))) isClosed_singleton
  have hv' : v ∈ S := ⟨mem_closedBall.mpr le_rfl, he⟩
  obtain ⟨w, hw, hmin⟩ := hc.exists_isMinOn ⟨v, hv'⟩ (continuous_id.dist continuous_const).continuousOn
    (f := fun u => dist u c)
  have hw' : q w = 0 := hw.2
  have hpos : 0 < dist w c := dist_pos.mpr (fun h => hn (h ▸ hw'))
  have hle : dist w c ≤ dist v c := hmin hv'
  refine ⟨dist w c, hpos, hle.trans (mem_ball.mp hv).le, ?_, fun _ => ⟨w, mem_sphere.mpr rfl, hw'⟩⟩
  intro u hu h
  exact (mem_ball.mp hu).not_ge (hmin ⟨mem_closedBall.mpr ((mem_ball.mp hu).le.trans hle), h⟩)

theorem chosen_root {c a : ℂ} {R : ℝ} (hR : 0 < R)
    {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball c R))
    (hn : ∀ u ∈ ball c R, q u ≠ 0) (ha : a ^ 2 = q c) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball c R) ∧ s c = a ∧
      ∀ u ∈ ball c R, s u ^ 2 = q u := by
  obtain ⟨s, hd, he⟩ := MLC.Quad.NT.exists_sqrt hR hq hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((he c (mem_ball_self hR)).trans ha.symm) with h | h
  · exact ⟨s, hd, h, he⟩
  · exact ⟨fun u => -(s u), hd.neg, by simp only [h, neg_neg],
      fun u hu => (neg_sq _).trans (he u hu)⟩

end MandelbrotArea.Kurik.Rate
