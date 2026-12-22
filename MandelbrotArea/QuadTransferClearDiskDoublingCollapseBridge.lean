module

public import MandelbrotArea.QuadTransferDoublingTwinRigidityBridge

/-!
# Pass 120: Unconditional Collapse of Shorter-Hit DoublingTwin into DropTwin & ClearDiskDoublingTwin Rigidity

This module proves that on InfiniteReturns c ∧ ¬Ample c, the shorter-hit branch of DoublingTwin
from Pass 119 collapses 100% unconditionally into DropTwin, sharpening Pass 118's 4-way exact
measure decomposition to {remainingBoundary, Periods.hidden} × {ClearDiskDoublingTwin, DropTwin}:

1. Shorter-hit DoublingTwin collapses into DropTwin (shorter_hit_doublingTwin_implies_dropTwin):
   If DoublingTwin c holds on InfiniteReturns c ∧ ¬Ample c and ClearDiskDoublingTwin c fails,
   then LocalSize.hit + Ramified.avoid + infinite_scores upgrades the shorter critical hits inside
   the shrinking comparison disks into genuine DropTwin witnesses (period G'_k + k < period H_k,
   k < period G'_k, k < score c G'_k, dist(G'_k, H_k) < (k+1)⁻¹ * dist(c, H_k)).
2. Sharpened sub-regime dichotomy (nonAmple_persistentPairs_clearDiskDoubling_or_dropTwin):
   Every c with InfiniteReturns c ∧ ¬Ample c ∧ FullPull.PersistentPairs c satisfies
   ClearDiskDoublingTwin c ∨ DropTwin c.
3. Fixed-scale Marked.Based & companion-double extraction (clearDiskDoublingTwin_fixed_scale_marked_based):
   Whenever a ClearDiskDoublingTwin witness clears a fixed comparison disk at scale ε and offset N,
   Ramified.offset_extend yields a Marked.Based model on ball (central H_k) (δ * dist(c, H_k)) and
   Ramified.force_double yields a period-doubling companion inside ball (central H_k) (ε * dist(c, H_k)).
4. Strict shorter-component exclusion zone (clearDiskDoublingTwin_shorter_component_exclusion):
   Via Ramified.smaller_dist_offset, every witness k of ClearDiskDoublingTwin excludes ALL hyperbolic
   components U with period U + m k < period (H k) from ball (central H_k) ((m k + 1)⁻¹ * dist(c, H_k)).
5. Sharpened 4-way exact measure decomposition (infiniteReturns_null_iff_clearDiskDoubling_and_dropTwin_null):
   volume {c : ℂ | Renorm.InfiniteReturns c} = 0 is unconditionally equivalent to zero measure on
   all four cells {remainingBoundary, Periods.hidden} × {ClearDiskDoublingTwin, DropTwin}.
-/

namespace MandelbrotArea.QuadTransferClearDiskDoublingCollapseBridge

noncomputable section

open scoped Topology
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.QuadTransferPersistentPairsCascadeHiddenBridge
open MandelbrotArea.QuadTransferPersistentPairsSubregimeFourfoldBridge
open MandelbrotArea.QuadTransferDoublingTwinRigidityBridge

/-- Clear-disk period-doubling twin sub-regime:
uniform Slow (A, B) witness sequence with period (G_k) = 2 * period (H_k),
2 * period (H_k) + k < n_k, and a clear shrinking comparison disk
clear (central H_k) ((m_k + 1)⁻¹ * dist(c, H_k)) (period H_k - 1 - m_k) with k ≤ m_k. -/
@[expose] public def ClearDiskDoublingTwin (c : ℂ) : Prop :=
  ∃ (A B : ℝ), 0 < A ∧ 1 ≤ B ∧
    ∃ (n : ℕ → ℕ) (z : ℕ → ℂ) (H G : ℕ → ↑components) (m : ℕ → ℕ),
      ∀ k : ℕ,
        k ≤ m k ∧
        k < n k ∧
        ‖z k‖ < ((k : ℝ) + 1)⁻¹ ∧
        Slow c (z k) (n k) A B ∧
        Both c (z k) (n k) k (((k : ℝ) + 1)⁻¹) ∧
        Stops c (z k) (n k) (H k) ∧
        k < period (H k) ∧
        (k : ℝ) < score c (H k) ∧
        k < period (G k) ∧
        (k : ℝ) < score c (G k) ∧
        period (G k) = 2 * period (H k) ∧
        2 * period (H k) + k < n k ∧
        dist (central (G k)).val (central (H k)).val <
          ((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val ∧
        clear (central (H k)).val (((m k : ℝ) + 1)⁻¹ * dist c (central (H k)).val)
          (period (H k) - 1 - m k)

private lemma both_mono_local {c z : ℂ} {n N₁ N₂ : ℕ} {ε₁ ε₂ : ℝ}
    (hN : N₁ ≤ N₂) (hε : ε₁ ≤ ε₂) (hboth : Both c z n N₂ ε₁) :
    Both c z n N₁ ε₂ := by
  obtain ⟨hN2n, ⟨H, hstop, hN2H, hscH, G, hN2G, hscG, hbr, hdist⟩, hrad⟩ := hboth
  have hN12 : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr hN
  refine ⟨lt_of_le_of_lt hN hN2n, ?_, fun j hj => ?_⟩
  · refine ⟨H, hstop, lt_of_le_of_lt hN hN2H, lt_of_le_of_lt hN12 hscH,
      G, lt_of_le_of_lt hN hN2G, lt_of_le_of_lt hN12 hscG, ?_, ?_⟩
    · rcases hbr with hdrop | ⟨hdbl, hlen⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨hdbl, by omega⟩
    · exact lt_of_lt_of_le hdist (mul_le_mul_of_nonneg_right hε dist_nonneg)
  · obtain ⟨hlo, hhi⟩ := hrad j (le_trans hj hN)
    have hreach_nn : 0 ≤ reach c z n := by
      have : 0 ≤ dist c (central H).val := dist_nonneg
      rwa [hstop.dist_eq] at this
    exact ⟨hlo, le_trans hhi (mul_le_mul_of_nonneg_right (by linarith) hreach_nn)⟩

private lemma inv_succ_anti_local {k m : ℕ} (h : k ≤ m) :
    ((m : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkm : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  exact inv_anti₀ hk hkm

/-- Original Theorem 1 (Unconditional collapse of shorter-hit DoublingTwin into DropTwin):
On InfiniteReturns c ∧ ¬Ample c, any DoublingTwin c satisfies ClearDiskDoublingTwin c ∨ DropTwin c. -/
public theorem shorter_hit_doublingTwin_implies_dropTwin
    {c : ℂ} (hinf : InfiniteReturns c) (hna : ¬Ample c) (hdbl : DoublingTwin c) :
    ClearDiskDoublingTwin c ∨ DropTwin c := by
  obtain ⟨A, B, hA, hB, n, z, H, G, hspec⟩ := hdbl
  by_cases hcl : ∃ᶠ m in atTop, clear (central (H m)).val
      (((m : ℝ) + 1)⁻¹ * dist c (central (H m)).val) (period (H m) - 1 - m)
  · left
    have hex : ∀ k : ℕ, ∃ m, k ≤ m ∧ clear (central (H m)).val
        (((m : ℝ) + 1)⁻¹ * dist c (central (H m)).val) (period (H m) - 1 - m) :=
      fun k => frequently_atTop.mp hcl k
    choose φ hφ using hex
    refine ⟨A, B, hA, hB, n ∘ φ, z ∘ φ, H ∘ φ, G ∘ φ, φ, fun k => ?_⟩
    have hs := hspec (φ k)
    have hge := (hφ k).1
    have hinv := inv_succ_anti_local hge
    have hcast : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr hge
    exact ⟨hge,
      lt_of_le_of_lt hge hs.1,
      lt_of_lt_of_le hs.2.1 hinv,
      hs.2.2.1,
      both_mono_local hge hinv hs.2.2.2.1,
      hs.2.2.2.2.1,
      lt_of_le_of_lt hge hs.2.2.2.2.2.1,
      lt_of_le_of_lt hcast hs.2.2.2.2.2.2.1,
      lt_of_le_of_lt hge hs.2.2.2.2.2.2.2.1,
      lt_of_le_of_lt hcast hs.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.1,
      lt_of_le_of_lt (Nat.add_le_add_left hge _) hs.2.2.2.2.2.2.2.2.2.2.1,
      lt_of_lt_of_le hs.2.2.2.2.2.2.2.2.2.2.2 (mul_le_mul_of_nonneg_right hinv dist_nonneg),
      (hφ k).2⟩
  · right
    have hev : ∀ᶠ m in atTop, ∃ w ∈ ball (central (H m)).val
        (((m : ℝ) + 1)⁻¹ * dist c (central (H m)).val),
        ∃ i < period (H m) - 1 - m, critical i w = 0 := by
      filter_upwards [not_frequently.mp hcl] with m hm
      unfold clear at hm
      push Not at hm
      exact hm
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev
    have hdrop_k : ∀ k : ℕ, ∃ (nk : ℕ) (zk : ℂ) (Hk Gk : ↑components),
        k < nk ∧ ‖zk‖ < ((k : ℝ) + 1)⁻¹ ∧ Slow c zk nk A B ∧
        Both c zk nk k (((k : ℝ) + 1)⁻¹) ∧ Stops c zk nk Hk ∧
        k < period Hk ∧ (k : ℝ) < score c Hk ∧
        k < period Gk ∧ (k : ℝ) < score c Gk ∧
        period Gk + k < period Hk ∧
        dist (central Gk).val (central Hk).val < ((k : ℝ) + 1)⁻¹ * dist c (central Hk).val := by
      intro k
      have hposk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hfin_sc : {U : ↑components | score c U ≤ (k : ℝ) + 1}.Finite :=
        not_infinite.mp fun hi => hna (infinite_scores hposk hi)
      have hfin : ({U : ↑components | period U ≤ k} ∪ {U : ↑components | score c U ≤ (k : ℝ) + 1}).Finite :=
        (Ramified.finite k).union hfin_sc
      obtain ⟨δ, hδ_pos, havoid⟩ := Ramified.avoid hinf hfin
      obtain ⟨m₁, hm₁⟩ := exists_nat_gt (δ⁻¹)
      set m := max (max k m₀) m₁
      have hkm : k ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
      have hm0m : m₀ ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
      have hm1m : m₁ ≤ m := le_max_right _ _
      have hm_inv_lt_δ : ((m : ℝ) + 1)⁻¹ < δ := by
        have h1 : δ⁻¹ < (m : ℝ) + 1 := by
          have : (m₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm1m
          linarith
        exact (inv_lt_comm₀ (by positivity) hδ_pos).mpr h1
      have hs := hspec m
      have hinv := inv_succ_anti_local hkm
      have hcast : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
      obtain ⟨w, hw_ball, i, hi_lt, hcrit⟩ := hm₀ m hm0m
      obtain ⟨G', hG'_val, hG'_dvd⟩ := LocalSize.hit hcrit
      have hG'_per_le : period G' ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hG'_dvd
      have hG'_drop : period G' + k < period (H m) := by omega
      have hdist_m : dist (central G').val (central (H m)).val <
          ((m : ℝ) + 1)⁻¹ * dist c (central (H m)).val := by
        rw [hG'_val]
        exact Metric.mem_ball.mp hw_ball
      have hpos_distH : 0 < dist c (central (H m)).val := by
        rw [hs.2.2.2.2.1.dist_eq]
        exact Ramified.positive hinf (Nat.zero_lt_of_lt hs.1) hs.2.2.1.1
      have hdist_δ : dist (central G').val (central (H m)).val < δ * dist c (central (H m)).val :=
        lt_trans hdist_m (mul_lt_mul_of_pos_right hm_inv_lt_δ hpos_distH)
      have hz_δ : ‖z m‖ < δ := lt_trans hs.2.1 hm_inv_lt_δ
      have hnotT := havoid hs.2.2.1.1 hz_δ hs.2.2.2.2.1 G' hdist_δ
      have hk_perG' : k < period G' := lt_of_not_ge fun hle => hnotT (Or.inl hle)
      have hk_scG' : (k : ℝ) < score c G' := by
        have hgt : (k : ℝ) + 1 < score c G' := lt_of_not_ge fun hle => hnotT (Or.inr hle)
        linarith
      exact ⟨n m, z m, H m, G',
        lt_of_le_of_lt hkm hs.1,
        lt_of_lt_of_le hs.2.1 hinv,
        hs.2.2.1,
        both_mono_local hkm hinv hs.2.2.2.1,
        hs.2.2.2.2.1,
        lt_of_le_of_lt hkm hs.2.2.2.2.2.1,
        lt_of_le_of_lt hcast hs.2.2.2.2.2.2.1,
        hk_perG',
        hk_scG',
        hG'_drop,
        lt_of_lt_of_le hdist_m (mul_le_mul_of_nonneg_right hinv dist_nonneg)⟩
    choose n' z' H' G' hdrop_spec using hdrop_k
    exact ⟨A, B, hA, hB, n', z', H', G', hdrop_spec⟩

/-- Original Theorem 2 (Sharpened sub-regime dichotomy on InfiniteReturns ∧ ¬Ample):
Every c with InfiniteReturns c ∧ ¬Ample c ∧ FullPull.PersistentPairs c satisfies
ClearDiskDoublingTwin c ∨ DropTwin c. -/
public theorem nonAmple_persistentPairs_clearDiskDoubling_or_dropTwin
    {c : ℂ} (hinf : InfiniteReturns c) (hna : ¬Ample c) (hpp : FullPull.PersistentPairs c) :
    ClearDiskDoublingTwin c ∨ DropTwin c := by
  rcases persistentPairs_subregime_dichotomy hinf hpp with hdbl | hdrop
  · exact shorter_hit_doublingTwin_implies_dropTwin hinf hna hdbl
  · exact Or.inr hdrop

/-- Original Theorem 3 (Fixed-scale Marked.Based & companion-double extraction):
For any InfiniteReturns c with ¬Ample c and any fixed ε > 0 and N : ℕ, there exist δ ∈ (0, ε]
and r > 0 such that every Slow (n, z, H) with ‖z‖ < r, Stops c z n H, and
clear (central H) (ε * dist(c, H)) (period H - 1 - N) admits BOTH:
- a Marked.Based model on ball (central H) (δ * dist(c, H)) of depth period H - 1, AND
- a period-doubling companion G' with period G' = 2 * period H inside ball (central H) (ε * dist(c, H)). -/
public theorem clearDiskDoublingTwin_fixed_scale_marked_based
    {c : ℂ} {ε : ℝ} (hinf : InfiniteReturns c) (hna : ¬Ample c) (hε : 0 < ε) (N : ℕ) :
    ∃ δ r : ℝ, 0 < δ ∧ δ ≤ ε ∧ 0 < r ∧ ∀ {n : ℕ} {z : ℂ} {H : ↑components},
      ‖z‖ < r → (quad c)^[n] z = 0 → Stops c z n H →
      clear (central H).val (ε * dist c (central H).val) (period H - 1 - N) →
      (∃ f, Renorm.Visits.Punctures.Contacts.Marked.Based
          (central H).val (δ * dist c (central H).val) (period H - 1) f) ∧
      (∃ G' : ↑components, period G' = 2 * period H ∧
          dist (central G').val (central H).val < ε * dist c (central H).val) := by
  obtain ⟨δ, r₁, hδ, hδε, hr₁, hoff⟩ := Ramified.offset_extend hinf hε N
  obtain ⟨r₂, hr₂, hfd⟩ := Ramified.force_double hinf hna hε N
  refine ⟨δ, min r₁ r₂, hδ, hδε, lt_min hr₁ hr₂, fun hz hzero hstop hcl => ?_⟩
  obtain ⟨hz₁, hz₂⟩ := lt_min_iff.mp hz
  exact ⟨hoff hz₁ hzero hstop hcl, hfd hz₂ hzero hstop hcl⟩

/-- Original Theorem 4 (Strict shorter-component exclusion zone on ClearDiskDoublingTwin):
Every ClearDiskDoublingTwin c admits witnesses (H_k, G_k, m_k) with k ≤ m_k such that:
- G_k has period (G_k) = 2 * period (H_k) and sits strictly inside ball (central H_k) ((k+1)⁻¹ * dist(c, H_k)),
- while EVERY hyperbolic component U with period U + m_k < period (H_k) is strictly excluded
  from ball (central H_k) ((m_k + 1)⁻¹ * dist(c, H_k)). -/
public theorem clearDiskDoublingTwin_shorter_component_exclusion
    {c : ℂ} (hcl : ClearDiskDoublingTwin c) :
    ∃ (H G : ℕ → ↑components) (m : ℕ → ℕ),
      ∀ k : ℕ,
        k ≤ m k ∧
        period (G k) = 2 * period (H k) ∧
        dist (central (G k)).val (central (H k)).val <
          ((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val ∧
        ∀ U : ↑components, period U + m k < period (H k) →
          ((m k : ℝ) + 1)⁻¹ * dist c (central (H k)).val ≤
            dist (central U).val (central (H k)).val := by
  obtain ⟨_, _, _, _, _, _, H, G, m, hspec⟩ := hcl
  refine ⟨H, G, m, fun k => ⟨(hspec k).1, (hspec k).2.2.2.2.2.2.2.2.2.2.1,
    (hspec k).2.2.2.2.2.2.2.2.2.2.2.2.1, fun U hU => ?_⟩⟩
  exact Ramified.smaller_dist_offset (hspec k).2.2.2.2.2.2.2.2.2.2.2.2.2 hU

/-- Original Theorem 5 (Sharpened 4-way exact measure decomposition of the main goal):
volume {c : ℂ | Renorm.InfiniteReturns c} = 0 is unconditionally equivalent to zero measure on
all four cells {remainingBoundary, Periods.hidden} × {ClearDiskDoublingTwin, DropTwin}. -/
public theorem infiniteReturns_null_iff_clearDiskDoubling_and_dropTwin_null :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ ClearDiskDoublingTwin c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ DropTwin c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ ClearDiskDoublingTwin c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ DropTwin c} = 0 := by
  constructor
  · intro h0
    exact ⟨measure_mono_null (fun _ hc => hc.1) h0,
      measure_mono_null (fun _ hc => hc.1) h0,
      measure_mono_null (fun _ hc => hc.1) h0,
      measure_mono_null (fun _ hc => hc.1) h0⟩
  · rintro ⟨hrcl, hrdr, hhcl, hhdr⟩
    rw [infiniteReturns_null_iff_remainingBoundary_and_hidden_persistentPairs_null.2]
    constructor
    · refine measure_mono_null
        (t := ({c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ ClearDiskDoublingTwin c} ∪
          {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ DropTwin c}) ∪
          {c : ℂ | Ample c})
        ?_ (measure_union_null (measure_union_null hrcl hrdr) Renorm.Landing.all_ample_null)
      rintro c ⟨hinf, hpp, hrem⟩
      by_cases hamp : Ample c
      · exact Or.inr hamp
      · rcases nonAmple_persistentPairs_clearDiskDoubling_or_dropTwin hinf hamp hpp with hcl | hdr
        · exact Or.inl (Or.inl ⟨hinf, hrem, hcl⟩)
        · exact Or.inl (Or.inr ⟨hinf, hrem, hdr⟩)
    · refine measure_mono_null
        (t := ({c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ ClearDiskDoublingTwin c} ∪
          {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ DropTwin c}) ∪
          {c : ℂ | Ample c})
        ?_ (measure_union_null (measure_union_null hhcl hhdr) Renorm.Landing.all_ample_null)
      rintro c ⟨hinf, hpp, hh⟩
      by_cases hamp : Ample c
      · exact Or.inr hamp
      · rcases nonAmple_persistentPairs_clearDiskDoubling_or_dropTwin hinf hamp hpp with hcl | hdr
        · exact Or.inl (Or.inl ⟨hinf, hh, hcl⟩)
        · exact Or.inl (Or.inr ⟨hinf, hh, hdr⟩)

end

end MandelbrotArea.QuadTransferClearDiskDoublingCollapseBridge
