module

public import MLC.PropositionA3

/-!
# Analytic compactness from local area estimates

The normalized differentials need only be holomorphic on a given disk
eventually. Mean value gives a uniform estimate on a smaller disk, so
Montel along a free ultrafilter applies. A compact exhaustion extracts
an ordinary subsequence without requiring continuity of any of the
early functions on the entire limiting domain.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Kurik.Rate

/-- A bound on the integral of the norm over a compact disk gives a
pointwise bound throughout the concentric half-disk. -/
theorem norm_le_of_area_bound {f : ℂ → ℂ} {x y : ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall x r))
    (hB : (∫ z in closedBall x r, ‖f z‖) ≤ B) (hy : y ∈ ball x (r / 2)) :
    ‖f y‖ ≤ B / (π * (r / 4) ^ 2) := by
  have hsub : ball y (r / 2) ⊆ closedBall x r :=
    (ball_subset_ball' (by linarith [mem_ball.mp hy] : r / 2 + dist y x ≤ r)).trans
      ball_subset_closedBall
  have hsmall : ball y (r / 4) ⊆ closedBall x r :=
    (ball_subset_ball (by linarith : r / 4 ≤ r / 2)).trans hsub
  have hi : IntegrableOn f (closedBall x r) :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hm := MLC.Ident.area_mean (x := y) (g := f) (r := r / 4) (R := r / 2)
    (by positivity) (by linarith) (hf.mono hsub)
  rw [le_div_iff₀ (by positivity), mul_comm]
  calc
    π * (r / 4) ^ 2 * ‖f y‖ = ‖∫ z in ball y (r / 4), f z‖ := by
      rw [hm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ ∫ z in ball y (r / 4), ‖f z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z in closedBall x r, ‖f z‖ :=
      setIntegral_mono_set hi.norm (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall hsmall)
    _ ≤ B := hB

/-- Pass from convergence along a filter refining the tails to convergence
along a strictly increasing sequence. The functions may be arbitrary off U. -/
theorem subseq_of_locallyUniformlyOn {U : Set ℂ} {F : ℕ → ℂ → ℂ} {q : ℂ → ℂ}
    {l : Filter ℕ} [l.NeBot] (hU : IsOpen U) (hl : l ≤ atTop)
    (h : TendstoLocallyUniformlyOn F q l U) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoLocallyUniformlyOn (F ∘ φ) q atTop U := by
  let _ : LocallyCompactSpace U := hU.locallyCompactSpace
  let K : CompactExhaustion U := CompactExhaustion.choice U
  let D (n : ℕ) : Set ℂ := Subtype.val '' K n
  have hD (n : ℕ) : TendstoUniformlyOn F q l (D n) := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp h
    · rintro _ ⟨z, -, rfl⟩
      exact z.property
    · exact (K.isCompact n).image continuous_subtype_val
  have pick (n : ℕ) : ∃ j : ℕ, n ≤ j ∧
      ∀ z ∈ D n, dist (q z) (F j z) < 1 / ((n : ℝ) + 1) := by
    have hn : ∀ᶠ j in l, n ≤ j := (eventually_ge_atTop n).filter_mono hl
    exact (hn.and ((Metric.tendstoUniformlyOn_iff.mp (hD n)) _ (by positivity))).exists
  choose u hu hclose using pick
  obtain ⟨φ, hφ, hcomp⟩ := strictMono_subseq_of_id_le hu
  refine ⟨u ∘ φ, hcomp, Metric.tendstoLocallyUniformlyOn_iff.mpr ?_⟩
  intro ε hε x hx
  obtain ⟨m, hm⟩ := K.exists_mem_nhds ⟨x, hx⟩
  have hnh : D m ∈ 𝓝[U] x := by
    have he := map_nhds_subtype_val (⟨x, hx⟩ : U)
    exact he ▸ image_mem_map hm
  have hε' : ∀ᶠ n in atTop, 1 / ((φ n : ℝ) + 1) < ε :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually
      (gt_mem_nhds hε)
  refine ⟨D m, hnh, ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop m), hε'] with n hn he z hz
  exact (hclose (φ n) z (image_mono (K.subset hn) hz)).trans he

/-- Local estimates by the area of the norm. Early terms may have poles
on the disk witnessing eventual control. -/
def LocalAreaBound (F : ℕ → ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ x ∈ U, ∃ r > 0, ∃ B : ℝ, ∀ᶠ n in atTop,
    DifferentiableOn ℂ (F n) (closedBall x r) ∧ (∫ z in closedBall x r, ‖F n z‖) ≤ B

/-- It suffices to supply the bound and eventual holomorphy on each
compact disk in the open domain. -/
theorem localAreaBound_of_closedBall {U : Set ℂ} {F : ℕ → ℂ → ℂ} (hU : IsOpen U)
    (h : ∀ x : ℂ, ∀ r : ℝ, 0 < r → closedBall x r ⊆ U → ∃ B : ℝ, ∀ᶠ n in atTop,
      DifferentiableOn ℂ (F n) (closedBall x r) ∧ (∫ z in closedBall x r, ‖F n z‖) ≤ B) :
    LocalAreaBound F U := by
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  exact ⟨r, hr, h x r hr hsub⟩

/-- The neighborhood of eventual holomorphy may depend on its center.
The area bound is only used on a smaller compact disk in that neighborhood. -/
theorem localAreaBound_of_eventually_holomorphic {U : Set ℂ} {F : ℕ → ℂ → ℂ}
    (hU : IsOpen U)
    (hd : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) V)
    (hb : ∀ x : ℂ, ∀ r : ℝ, 0 < r → closedBall x r ⊆ U → ∃ B : ℝ, ∀ᶠ n in atTop,
      (∫ z in closedBall x r, ‖F n z‖) ≤ B) :
    LocalAreaBound F U := by
  intro x hx
  obtain ⟨V, hV, hF⟩ := hd x hx
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hV (hU.mem_nhds hx))
  obtain ⟨B, hB⟩ := hb x r hr (hsub.trans inter_subset_right)
  refine ⟨r, hr, B, ?_⟩
  filter_upwards [hF, hB] with n hn hbn
  exact ⟨hn.mono (hsub.trans inter_subset_left), hbn⟩

/-- Montel compactness on a varying domain of holomorphy, directly from
local area bounds. -/
theorem LocalAreaBound.subseq {U : Set ℂ} {F : ℕ → ℂ → ℂ} (h : LocalAreaBound F U)
    (hU : IsOpen U) :
    ∃ (φ : ℕ → ℕ) (q : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ q U ∧
      TendstoLocallyUniformlyOn (F ∘ φ) q atTop U := by
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  obtain ⟨q, hq, hlim⟩ := MLC.Ident.montel (𝒰 := 𝒰) hU (F := F) (by
    intro x hx
    obtain ⟨r, hr, B, hB⟩ := h x hx
    refine ⟨r / 2, by positivity, B / (π * (r / 4) ^ 2), ?_⟩
    filter_upwards [hB.filter_mono h𝒰] with n hn
    exact ⟨hn.1.mono ((ball_subset_ball (by linarith : r / 2 ≤ r)).trans ball_subset_closedBall),
      fun _ hy => norm_le_of_area_bound hr hn.1 hn.2 hy⟩)
  obtain ⟨φ, hφ, hc⟩ := subseq_of_locallyUniformlyOn hU h𝒰 hlim
  exact ⟨φ, q, hφ, hq, hc⟩

/-- Agreement on a disk determines a holomorphic function on a connected
open set. -/
theorem eqOn_of_eqOn_disk {U : Set ℂ} {q g : ℂ → ℂ} {x : ℂ} {r : ℝ}
    (hU : IsOpen U) (hc : IsPreconnected U)
    (hq : DifferentiableOn ℂ q U) (hg : DifferentiableOn ℂ g U)
    (hr : 0 < r) (hsub : ball x r ⊆ U) (he : EqOn q g (ball x r)) :
    EqOn q g U := by
  refine (hq.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd hU) hc (hsub (mem_ball_self hr)) ?_
  filter_upwards [ball_mem_nhds x hr] with z hz using he hz

/-- Observer normalization makes the limit nonzero on some point of
every open patch of the limiting complement. -/
theorem LocalAreaBound.subseq_normalized {U : Set ℂ} {F : ℕ → ℂ → ℂ}
    (h : LocalAreaBound F U) (hU : IsOpen U) (hc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hF : ∀ᶠ n in atTop, F n 0 = 1) :
    ∃ (φ : ℕ → ℕ) (q : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ q U ∧
      TendstoLocallyUniformlyOn (F ∘ φ) q atTop U ∧ q 0 = 1 ∧
      ∀ V : Set ℂ, IsOpen V → V.Nonempty → V ⊆ U → ∃ z ∈ V, q z ≠ 0 := by
  obtain ⟨φ, q, hφ, hq, hlim⟩ := h.subseq hU
  have hnorm : (fun n => (F ∘ φ) n 0) =ᶠ[atTop] fun _ => 1 :=
    hφ.tendsto_atTop.eventually hF
  have hq0 : q 0 = 1 := tendsto_nhds_unique (hlim.tendsto_at h0)
    (tendsto_const_nhds.congr' hnorm.symm)
  refine ⟨φ, q, hφ, hq, hlim, hq0, ?_⟩
  rintro V hopen ⟨x, hx⟩ hsub
  by_contra! hz
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hopen x hx
  have he := eqOn_of_eqOn_disk (g := fun _ => 0) hU hc hq (differentiableOn_const 0) hr
    (hrV.trans hsub) (fun z h => hz z (hrV h))
  exact one_ne_zero (hq0.symm.trans (he h0))

end MandelbrotArea.Kurik.Rate
