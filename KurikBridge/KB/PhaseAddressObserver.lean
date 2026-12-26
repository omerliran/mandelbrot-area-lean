module

public import KB.PhaseAddressLimit
public import MLC.FirstStep

/-!
# Passing clearance through univalent observer charts

Koebe's quarter theorem keeps a fixed ball about the limiting chart
value free of the moving observer marks. This needs only the implication
that a mark in the chart image comes from a postcritical input.
-/

public section

open Set Function Metric Filter MLC
open scoped Topology

namespace MandelbrotArea.Kurik.Rate

/-- An inverse chart whose marked inputs are confined to A sends
the complement of A to the complement of the limiting observed set. -/
theorem markLimit_chart_avoids {E F : ℕ → Set ℂ} {A B D : Set ℂ}
    {U : ℕ → ℂ → ℂ} {V : ℂ → ℂ} (hE : MarkLimit E A) (hF : MarkLimit F B)
    (hne : ∀ i, (F i).Nonempty) (hD : IsOpen D)
    (hd : ∀ i, DifferentiableOn ℂ (U i) D) (hi : ∀ i, InjOn (U i) D)
    (hm : ∀ i w, w ∈ D → U i w ∈ F i → w ∈ E i)
    (hl : TendstoLocallyUniformlyOn U V atTop D)
    (hvd : DifferentiableOn ℂ V D) (hvi : InjOn V D)
    {w : ℂ} (hw : w ∈ D) (hwa : w ∉ A) : V w ∉ B := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hD.inter hE.closed.isOpen_compl).mem_nhds (show w ∈ D ∩ Aᶜ from ⟨hw, hwa⟩))
  have hsub : ball w r ⊆ D := ball_subset_closedBall.trans (hball.trans inter_subset_left)
  have hdis : Disjoint (closedBall w r) A :=
    disjoint_left.mpr fun _ hx => (hball hx).2
  have hlow : ∀ᶠ i in atTop, r * ‖deriv (U i) w‖ / 4 ≤ infDist (U i w) (F i) := by
    filter_upwards [hE.eventually_disjoint (isCompact_closedBall w r) hdis] with i he
    apply (le_infDist (hne i)).mpr
    intro z hz
    by_contra! hlt
    rw [dist_comm] at hlt
    obtain ⟨v, hv, rfl⟩ := koebe.quarter hr ((hd i).mono hsub) ((hi i).mono hsub)
      (mem_ball.mpr hlt)
    exact disjoint_left.mp he (ball_subset_closedBall hv) (hm i v (hsub hv) hz)
  have hdlim := ((((hl.deriv (.of_forall hd) hD).tendsto_at hw).norm.const_mul r).div_const 4)
  have hzero : Tendsto (fun i => dist (U i w) (V w)) atTop (𝓝 0) := by
    simpa only [dist_self] using (hl.tendsto_at hw).dist (tendsto_const_nhds (x := V w))
  have hup := (hF.pointwise (V w)).add hzero
  rw [add_zero] at hup
  have hle : r * ‖deriv V w‖ / 4 ≤ infDist (V w) B :=
    le_of_tendsto_of_tendsto hdlim hup
      (hlow.mono fun _ h => h.trans infDist_le_infDist_add_dist)
  have hp := koebe.deriv_ne hr (hvd.mono hsub) (hvi.mono hsub)
  exact (hF.closed.notMem_iff_infDist_pos hF.nonempty).mpr ((by positivity : 0 <
    r * ‖deriv V w‖ / 4).trans_le hle)

/-- A nonzero analytic germ has no zeros on the tail of an injective
sequence converging to its base point. The open-patch hypothesis is
exactly the one supplied by the normalized observer. -/
theorem eventually_nonzero_at_accumulation {B : Set ℂ} {q : ℂ → ℂ} {u : ℕ → ℂ}
    (hB : IsOpen B) (hd : DifferentiableOn ℂ q B)
    (hn : ∀ V : Set ℂ, IsOpen V → V.Nonempty → V ⊆ B → ∃ z ∈ V, q z ≠ 0)
    (hu : u 0 ∈ B) (hi : Injective u) (ht : Tendsto u atTop (𝓝 (u 0))) :
    ∀ᶠ k in atTop, q (u k) ≠ 0 := by
  have hpunct : Tendsto u atTop (𝓝[≠] u 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact fun he => hk.ne' (hi he)
  rcases (hd.analyticOnNhd hB _ hu).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (hB.mem_nhds hu) h)
    obtain ⟨z, hz, hnz⟩ := hn _ isOpen_ball ⟨_, mem_ball_self hr⟩ (hs.trans inter_subset_left)
    exact False.elim (hnz (hs hz).2)
  · exact hpunct.eventually h

namespace Phases

variable {c : ℂ} (P : Phases c)

/-- A forward orbit mark in observer coordinates necessarily has a
postcritical image in central coordinates. -/
theorem observer_mark_input {M n t : ℕ} {a w v : ℂ}
    (hf : (f c)^[t] (observerMap (marks c M) a v) = (diam (P.X n 0) : ℂ) * w)
    (hv : v ∈ observerMarks (marks c M) a) : w ∈ P.scaledPost n := by
  change observerMap (marks c M) a v ∈ marks c M at hv
  obtain ⟨j, hj⟩ := hv
  change x c j.val = observerMap (marks c M) a v at hj
  rw [← hj] at hf
  have hD : (diam (P.X n 0) : ℂ) ≠ 0 := by exact_mod_cast (P.size n 0).ne'
  refine ⟨x c (t + j.val), subset_closure ⟨_, rfl⟩, ?_⟩
  rw [x, iterate_add_apply]
  change (f c)^[t] (x c j.val) / (diam (P.X n 0) : ℂ) = w
  rw [hf, mul_div_cancel_left₀ _ hD]

end Phases
end MandelbrotArea.Kurik.Rate
