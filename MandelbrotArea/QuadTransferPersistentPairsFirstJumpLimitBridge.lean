module

public import MandelbrotArea.QuadTransferPersistentPairsSurgeryEightfoldBridge
public import MandelbrotArea.RamifiedSuffixRadius
public import MandelbrotArea.RamifiedSynchronization
public import MandelbrotArea.RamifiedLimit

/-!
# Pass 116: Original Quantitative Anatomy of FullPull.PersistentPairs

This module performs an original mathematical analysis of the exact remaining bottleneck
Renorm.InfiniteReturns c ∧ FullPull.PersistentPairs c identified in Pass 109
(infiniteReturns_null_iff_persistentPairs_null).

Key original results proved here:
1. Nonzero orbit & exact first-jump characterization (persistentPairs_nonzero_orbit_and_exact_first_jump):
   For any Slow c z n A B preimage with Stops c z n H and 1 < period H, every iterate
   (quad c)^[j] z (j < n) is nonzero, period H ≤ n, radius c z n j = reach c z n
   holds with exact equality on the entire plateau j ≤ n - period H, and the exact
   strict first jump occurs at j* = n - period H + 1: reach c z n < radius c z n j*.
2. Canonical witness sequence (persistentPairs_witness_sequence):
   Every c ∈ coreExceptional with InfiniteReturns c admits an explicit witness sequence
   (n_k, z_k, H_k, G_k) with uniform Slow bounds (A, B), ‖z_k‖ < (k+1)⁻¹,
   Both c (z_k) (n_k) k (k+1)⁻¹, and twin hyperbolic components (H_k, G_k).
3. Asymptotic distance & suffix-radius lock (persistentPairs_asymptotic_distance_and_radius_lock):
   Along the witness sequence, dist c (central H_k) → infDist c Mᶜ,
   dist c (central G_k) → infDist c Mᶜ, dist (central G_k) (central H_k) / dist c (central H_k) → 0,
   and for every fixed j : ℕ, radius c (z_k) (n_k) j → infDist c Mᶜ and
   radius c (z_k) (n_k) j / reach c (z_k) (n_k) → 1.
4. Frontier super-linear twin collapse (persistentPairs_frontier_superlinear_twin_collapse):
   If c ∈ frontier M, both central H_k → c and central G_k → c with super-linear
   twin collapse dist (central G_k) (central H_k) / dist c (central H_k) → 0 and
   diverging periods and scores.
5. Interior queer-component sphere twin accumulation
   (persistentPairs_interior_sphere_twin_accumulation):
   Compactness of closedBall c (infDist c Mᶜ + 1) yields a point w ∈ sphere c (infDist c Mᶜ)
   and a subsequence along which both central H_(φ m) → w and central G_(φ m) → w
   with diverging periods and scores.
6. Frontier / interior measure split
   (infiniteReturns_null_iff_frontier_and_interior_persistentPairs_null):
   Splits the main goal volume {c : ℂ | Renorm.InfiniteReturns c} = 0 cleanly into the
   frontier M and interior M halves of InfiniteReturns ∩ coreExceptional ∩ PersistentPairs.
-/

namespace MandelbrotArea.QuadTransferPersistentPairsFirstJumpLimitBridge

noncomputable section

open scoped Topology
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.Periods.Susceptibility
open MandelbrotArea.Periods.QuadTransferPersistentPairsSurgeryEightfoldBridge

private lemma iterate_quad_zero_eq_critical (c : ℂ) :
    ∀ k : ℕ, (quad c)^[k + 1] 0 = critical k c
  | 0 => by simp [quad, critical]
  | k + 1 => by
      rw [Function.iterate_succ_apply', iterate_quad_zero_eq_critical c k]
      rfl

private lemma slow_orbit_ne_zero {c z : ℂ} {n : ℕ} {A B : ℝ}
    (hinf : InfiniteReturns c) (hn : 0 < n) (hslow : Slow c z n A B) :
    z ≠ 0 ∧ ∀ j < n, (quad c)^[j] z ≠ 0 := by
  have hz0 : z ≠ 0 := by
    intro hzero
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h1 : (quad c)^[m + 1] 0 = 0 := by simpa [hzero] using hslow.1
    rw [iterate_quad_zero_eq_critical] at h1
    exact hinf.no_center m h1
  refine ⟨hz0, fun j hj hzj => ?_⟩
  have hle := hslow.2.1 j hj
  rw [hzj, norm_zero, mul_zero] at hle
  exact hz0 (norm_le_zero_iff.mp hle)

/-- Original Theorem 1 (Nonzero orbit & exact first-jump characterization):
For any Slow c z n A B preimage with Stops c z n H and 1 < period H:
- z ≠ 0 and every iterate (quad c)^[j] z (j < n) is nonzero,
- period H ≤ n,
- radius c z n j = reach c z n holds with exact equality for all j ≤ n - period H,
- the exact first strict jump occurs at j* = n - period H + 1:
  reach c z n < radius c z n (n - period H + 1),
- and infDist c Mᶜ ≤ dist c (central H).val. -/
public theorem persistentPairs_nonzero_orbit_and_exact_first_jump
    {c z : ℂ} {n : ℕ} {A B : ℝ} {H : ↑components}
    (hinf : InfiniteReturns c) (hn : 0 < n) (hslow : Slow c z n A B)
    (hstop : Stops c z n H) (hper1 : 1 < period H) :
    z ≠ 0 ∧
    (∀ j < n, (quad c)^[j] z ≠ 0) ∧
    period H ≤ n ∧
    (∀ j ≤ n - period H, radius c z n j = reach c z n) ∧
    reach c z n < radius c z n (n - period H + 1) ∧
    Metric.infDist c Mᶜ ≤ dist c (central H).val := by
  obtain ⟨hz0, horb⟩ := slow_orbit_ne_zero hinf hn hslow
  obtain ⟨_, j₀, q₀, _, _, hj₀, hsum, hper_eq, _, _, _⟩ := hstop.data
  have hper_le : period H ≤ n := by omega
  have hplateau : ∀ j ≤ n - period H, radius c z n j = reach c z n := by
    intro j hj
    have hsumj : j + period H ≤ n := by omega
    have hinh : Stops c ((quad c)^[j] z) (n - j) H := hstop.inherit hinf hslow.1 hsumj
    calc
      radius c z n j = reach c ((quad c)^[j] z) (n - j) := rfl
      _ = dist c (central H).val := hinh.dist_eq.symm
      _ = reach c z n := hstop.dist_eq
  have hjump : reach c z n < radius c z n (n - period H + 1) := hstop.jump hper1
  have hlow : Metric.infDist c Mᶜ ≤ dist c (central H).val := by
    rw [hstop.dist_eq]
    exact lower_reach hinf.exceptional_mem.2 hn hslow.1
  exact ⟨hz0, horb, hper_le, hplateau, hjump, hlow⟩

/-- Original Theorem 2 (Canonical witness sequence for PersistentPairs):
For every c ∈ coreExceptional with InfiniteReturns c, there exist uniform A > 0, B ≥ 1
and a sequence (n_k, z_k, H_k, G_k) with k < n_k, ‖z_k‖ < (k+1)⁻¹, z_k ≠ 0,
Slow c (z_k) (n_k) A B, Both c (z_k) (n_k) k (k+1)⁻¹, Stops c (z_k) (n_k) (H_k),
diverging periods and scores, and twin collapse
dist (central G_k) (central H_k) < (k+1)⁻¹ * dist c (central H_k). -/
public theorem persistentPairs_witness_sequence
    {c : ℂ} (hinf : InfiniteReturns c) (hcore : c ∈ coreExceptional) :
    ∃ (A B : ℝ), 0 < A ∧ 1 ≤ B ∧
      ∃ (n : ℕ → ℕ) (z : ℕ → ℂ) (H G : ℕ → ↑components),
        ∀ k : ℕ,
          k < n k ∧
          ‖z k‖ < ((k : ℝ) + 1)⁻¹ ∧
          z k ≠ 0 ∧
          Slow c (z k) (n k) A B ∧
          Both c (z k) (n k) k (((k : ℝ) + 1)⁻¹) ∧
          Stops c (z k) (n k) (H k) ∧
          k < period (H k) ∧
          (k : ℝ) < score c (H k) ∧
          k < period (G k) ∧
          (k : ℝ) < score c (G k) ∧
          (period (G k) + k < period (H k) ∨
            (period (G k) = 2 * period (H k) ∧ 2 * period (H k) + k < n k)) ∧
          dist (central (G k)).val (central (H k)).val <
            ((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val := by
  have hpp : FullPull.PersistentPairs c :=
    infiniteReturns_null_iff_persistentPairs_null.2.1 hcore hinf
  obtain ⟨A, B, hA, hB, hall⟩ := hpp
  have hex : ∀ k : ℕ, ∃ (nk : ℕ) (zk : ℂ) (Hk Gk : ↑components),
      k < nk ∧
      ‖zk‖ < ((k : ℝ) + 1)⁻¹ ∧
      zk ≠ 0 ∧
      Slow c zk nk A B ∧
      Both c zk nk k (((k : ℝ) + 1)⁻¹) ∧
      Stops c zk nk Hk ∧
      k < period Hk ∧
      (k : ℝ) < score c Hk ∧
      k < period Gk ∧
      (k : ℝ) < score c Gk ∧
      (period Gk + k < period Hk ∨
        (period Gk = 2 * period Hk ∧ 2 * period Hk + k < nk)) ∧
      dist (central Gk).val (central Hk).val < ((k : ℝ) + 1)⁻¹ * dist c (central Hk).val := by
    intro k
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨nk, zk, hnk_pos, hzk_lt, hslow, hboth⟩ := hall k (((k : ℝ) + 1)⁻¹) (((k : ℝ) + 1)⁻¹) hpos hpos
    have hboth' := hboth
    obtain ⟨hk_lt_n, ⟨Hk, hstop, hk_perH, hk_scH, Gk, hk_perG, hk_scG, hbranch, hdist⟩, _⟩ := hboth
    have hzk_ne : zk ≠ 0 := (slow_orbit_ne_zero hinf hnk_pos hslow).1
    exact ⟨nk, zk, Hk, Gk, hk_lt_n, hzk_lt, hzk_ne, hslow, hboth', hstop,
      hk_perH, hk_scH, hk_perG, hk_scG, hbranch, hdist⟩
  choose n z H G hspec using hex
  exact ⟨A, B, hA, hB, n, z, H, G, hspec⟩

/-- Original Theorem 3 (Asymptotic distance & suffix-radius lock):
For every c ∈ coreExceptional with InfiniteReturns c, there exists a witness sequence
(n_k, z_k, H_k, G_k) such that:
- z_k → 0,
- dist c (central H_k) → infDist c Mᶜ and dist c (central G_k) → infDist c Mᶜ,
- dist (central G_k) (central H_k) → 0 and
  dist (central G_k) (central H_k) / dist c (central H_k) → 0,
- for every fixed j : ℕ, radius c (z_k) (n_k) j → infDist c Mᶜ and
  radius c (z_k) (n_k) j / reach c (z_k) (n_k) → 1,
- and periods and scores of both H_k and G_k diverge to ∞. -/
public theorem persistentPairs_asymptotic_distance_and_radius_lock
    {c : ℂ} (hinf : InfiniteReturns c) (hcore : c ∈ coreExceptional) :
    ∃ (n : ℕ → ℕ) (z : ℕ → ℂ) (H G : ℕ → ↑components),
      Tendsto z atTop (𝓝 0) ∧
      Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) ∧
      Tendsto (fun k => dist c (central (G k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) ∧
      Tendsto (fun k => dist (central (G k)).val (central (H k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => dist (central (G k)).val (central (H k)).val /
        dist c (central (H k)).val) atTop (𝓝 0) ∧
      (∀ j : ℕ, Tendsto (fun k => radius c (z k) (n k) j) atTop (𝓝 (Metric.infDist c Mᶜ))) ∧
      (∀ j : ℕ, Tendsto (fun k => radius c (z k) (n k) j / reach c (z k) (n k)) atTop (𝓝 1)) ∧
      Tendsto (fun k => period (H k)) atTop atTop ∧
      Tendsto (fun k => period (G k)) atTop atTop ∧
      Tendsto (fun k => score c (H k)) atTop atTop ∧
      Tendsto (fun k => score c (G k)) atTop atTop := by
  obtain ⟨A, B, hA, _, n, z, H, G, hspec⟩ := persistentPairs_witness_sequence hinf hcore
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hz_tend : Tendsto z atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    exact squeeze_zero (fun k => norm_nonneg (z k)) (fun k => (hspec k).2.1.le) hinv
  have hreach_diff : Tendsto (fun k => reach c (z k) (n k) - Metric.infDist c Mᶜ) atTop (𝓝 0) := by
    refine Ramified.limit (C := fun _ => c) (Z := z) (N := n) ?_ hz_tend
    exact Eventually.of_forall fun k =>
      ⟨hinf.exceptional_mem, Nat.zero_lt_of_lt (hspec k).1, (hspec k).2.2.2.1.1⟩
  have hreach_tend : Tendsto (fun k => reach c (z k) (n k)) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have h1 := hreach_diff.add_const (Metric.infDist c Mᶜ)
    simpa [sub_add_cancel, zero_add] using h1
  have hdistH_tend : Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have heq : (fun k => dist c (central (H k)).val) = (fun k => reach c (z k) (n k)) :=
      funext fun k => (hspec k).2.2.2.2.2.1.dist_eq
    simpa [heq] using hreach_tend
  have hdistGH_tend : Tendsto (fun k => dist (central (G k)).val (central (H k)).val) atTop (𝓝 0) := by
    have hprod : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val) atTop (𝓝 (0 * Metric.infDist c Mᶜ)) :=
      hinv.mul hdistH_tend
    rw [zero_mul] at hprod
    exact squeeze_zero (fun k => dist_nonneg) (fun k => (hspec k).2.2.2.2.2.2.2.2.2.2.2.le) hprod
  have hdistG_tend : Tendsto (fun k => dist c (central (G k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have hlow : ∀ k, dist c (central (H k)).val - dist (central (G k)).val (central (H k)).val ≤
        dist c (central (G k)).val := fun k => by
      have htri := dist_triangle c (central (G k)).val (central (H k)).val
      linarith
    have hhigh : ∀ k, dist c (central (G k)).val ≤
        dist c (central (H k)).val + dist (central (G k)).val (central (H k)).val := fun k => by
      have htri := dist_triangle c (central (H k)).val (central (G k)).val
      rw [dist_comm (central (H k)).val (central (G k)).val] at htri
      linarith
    have h1 := hdistH_tend.sub hdistGH_tend
    have h2 := hdistH_tend.add hdistGH_tend
    rw [sub_zero] at h1
    rw [add_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 hlow hhigh
  have hratio_GH : Tendsto (fun k => dist (central (G k)).val (central (H k)).val /
      dist c (central (H k)).val) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => div_nonneg dist_nonneg dist_nonneg) (fun k => ?_) hinv
    have hposH : 0 < dist c (central (H k)).val := by
      rw [(hspec k).2.2.2.2.2.1.dist_eq]
      exact Ramified.positive hinf (Nat.zero_lt_of_lt (hspec k).1) (hspec k).2.2.2.1.1
    exact (div_le_iff₀ hposH).mpr (hspec k).2.2.2.2.2.2.2.2.2.2.2.le
  have hrad_ratio : ∀ j : ℕ,
      Tendsto (fun k => radius c (z k) (n k) j / reach c (z k) (n k)) atTop (𝓝 1) := by
    intro j
    refine Ramified.radius_ratio hinf hcore.2.2.2.2.2.2 j hA hz_tend ?_
    filter_upwards [eventually_ge_atTop j] with k hk
    exact ⟨lt_of_le_of_lt hk (hspec k).1, (hspec k).2.2.2.1.1, (hspec k).2.2.2.1.2.2⟩
  have hrad_tend : ∀ j : ℕ,
      Tendsto (fun k => radius c (z k) (n k) j) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    intro j
    have hmul := (hrad_ratio j).mul hreach_tend
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    refine Eventually.of_forall fun k => ?_
    have hpos : 0 < reach c (z k) (n k) :=
      Ramified.positive hinf (Nat.zero_lt_of_lt (hspec k).1) (hspec k).2.2.2.1.1
    exact div_mul_cancel₀ _ hpos.ne'
  have hperH : Tendsto (fun k => period (H k)) atTop atTop :=
    tendsto_atTop_mono (fun k => (hspec k).2.2.2.2.2.2.1.le) tendsto_id
  have hperG : Tendsto (fun k => period (G k)) atTop atTop :=
    tendsto_atTop_mono (fun k => (hspec k).2.2.2.2.2.2.2.2.1.le) tendsto_id
  have hscH : Tendsto (fun k => score c (H k)) atTop atTop :=
    tendsto_atTop_mono (fun k => (hspec k).2.2.2.2.2.2.2.1.le) tendsto_natCast_atTop_atTop
  have hscG : Tendsto (fun k => score c (G k)) atTop atTop :=
    tendsto_atTop_mono (fun k => (hspec k).2.2.2.2.2.2.2.2.2.1.le) tendsto_natCast_atTop_atTop
  exact ⟨n, z, H, G, hz_tend, hdistH_tend, hdistG_tend, hdistGH_tend, hratio_GH,
    hrad_tend, hrad_ratio, hperH, hperG, hscH, hscG⟩

/-- Original Theorem 4 (Frontier super-linear twin collapse):
For every c ∈ coreExceptional with InfiniteReturns c and c ∈ frontier M,
there exist twin hyperbolic component sequences (H_k, G_k) with:
- (central H_k).val → c and (central G_k).val → c,
- super-linear twin collapse dist (central G_k) (central H_k) / dist c (central H_k) → 0,
- and diverging periods and scores for both H_k and G_k. -/
public theorem persistentPairs_frontier_superlinear_twin_collapse
    {c : ℂ} (hinf : InfiniteReturns c) (hcore : c ∈ coreExceptional) (hfr : c ∈ frontier M) :
    ∃ H G : ℕ → ↑components,
      Tendsto (fun k => (central (H k)).val) atTop (𝓝 c) ∧
      Tendsto (fun k => (central (G k)).val) atTop (𝓝 c) ∧
      Tendsto (fun k => dist (central (G k)).val (central (H k)).val /
        dist c (central (H k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => period (H k)) atTop atTop ∧
      Tendsto (fun k => period (G k)) atTop atTop ∧
      Tendsto (fun k => score c (H k)) atTop atTop ∧
      Tendsto (fun k => score c (G k)) atTop atTop := by
  obtain ⟨_, _, H, G, _, hdistH, hdistG, _, hratio, _, _, hperH, hperG, hscH, hscG⟩ :=
    persistentPairs_asymptotic_distance_and_radius_lock hinf hcore
  have hinf0 : Metric.infDist c Mᶜ = 0 :=
    Metric.infDist_zero_of_mem_closure (by simpa [closure_compl] using hfr.2)
  rw [hinf0] at hdistH hdistG
  have hH_tend : Tendsto (fun k => (central (H k)).val) atTop (𝓝 c) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa [dist_comm] using hdistH)
  have hG_tend : Tendsto (fun k => (central (G k)).val) atTop (𝓝 c) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa [dist_comm] using hdistG)
  exact ⟨H, G, hH_tend, hG_tend, hratio, hperH, hperG, hscH, hscG⟩

/-- Original Theorem 5 (Interior queer-component sphere twin accumulation):
For every c ∈ coreExceptional with InfiniteReturns c, there exist a point
w ∈ sphere c (infDist c Mᶜ) and twin sequences (H_m, G_m) converging simultaneously
to w with diverging periods and scores. -/
public theorem persistentPairs_interior_sphere_twin_accumulation
    {c : ℂ} (hinf : InfiniteReturns c) (hcore : c ∈ coreExceptional) :
    ∃ w ∈ Metric.sphere c (Metric.infDist c Mᶜ),
      ∃ H G : ℕ → ↑components,
        Tendsto (fun m => (central (H m)).val) atTop (𝓝 w) ∧
        Tendsto (fun m => (central (G m)).val) atTop (𝓝 w) ∧
        Tendsto (fun m => period (H m)) atTop atTop ∧
        Tendsto (fun m => period (G m)) atTop atTop ∧
        Tendsto (fun m => score c (H m)) atTop atTop ∧
        Tendsto (fun m => score c (G m)) atTop atTop := by
  obtain ⟨_, _, H, G, _, hdistH, _, hdistGH, _, _, _, hperH, hperG, hscH, hscG⟩ :=
    persistentPairs_asymptotic_distance_and_radius_lock hinf hcore
  set R₀ := Metric.infDist c Mᶜ
  have hev_ball : ∀ᶠ k in atTop, (central (H k)).val ∈ Metric.closedBall c (R₀ + 1) := by
    have hlt : ∀ᶠ k in atTop, dist c (central (H k)).val < R₀ + 1 :=
      hdistH.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hlt] with k hk
    simpa [Metric.mem_closedBall, dist_comm] using hk.le
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev_ball
  have hcomp : IsCompact (Metric.closedBall c (R₀ + 1)) := isCompact_closedBall c (R₀ + 1)
  obtain ⟨w, _, φ, hφ_strict, hφ_tend⟩ :=
    hcomp.tendsto_subseq (x := fun m => (central (H (m + k₀))).val)
      (fun m => hk₀ (m + k₀) (Nat.le_add_left k₀ m))
  have hshift : Tendsto (fun m => φ m + k₀) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_right (φ m) k₀) hφ_strict.tendsto_atTop
  have hw_dist : dist w c = R₀ := by
    have h1 : Tendsto (fun m => dist c (central (H (φ m + k₀))).val) atTop (𝓝 (dist c w)) :=
      tendsto_const_nhds.dist hφ_tend
    have h2 : Tendsto (fun m => dist c (central (H (φ m + k₀))).val) atTop (𝓝 R₀) :=
      hdistH.comp hshift
    rw [dist_comm]
    exact tendsto_nhds_unique h1 h2
  have hw_sph : w ∈ Metric.sphere c R₀ := hw_dist
  have hG_tend : Tendsto (fun m => (central (G (φ m + k₀))).val) atTop (𝓝 w) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    have hGH_sub : Tendsto (fun m => dist (central (G (φ m + k₀))).val (central (H (φ m + k₀))).val)
        atTop (𝓝 0) := hdistGH.comp hshift
    have hHw_sub : Tendsto (fun m => dist (central (H (φ m + k₀))).val w) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hφ_tend
    have hsum := hGH_sub.add hHw_sub
    rw [add_zero] at hsum
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun m => dist_triangle _ (central (H (φ m + k₀))).val w) hsum
  exact ⟨w, hw_sph, fun m => H (φ m + k₀), fun m => G (φ m + k₀),
    hφ_tend, hG_tend, hperH.comp hshift, hperG.comp hshift, hscH.comp hshift, hscG.comp hshift⟩

/-- Original Theorem 6 (Frontier / interior measure split of the main goal):
The main conjecture volume {c : ℂ | Renorm.InfiniteReturns c} = 0 is unconditionally
equivalent to the conjunction of zero measure on the frontier M and interior M halves
of InfiniteReturns ∩ coreExceptional ∩ PersistentPairs. -/
public theorem infiniteReturns_null_iff_frontier_and_interior_persistentPairs_null :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧
        FullPull.PersistentPairs c ∧ c ∈ frontier M} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧
        FullPull.PersistentPairs c ∧ c ∈ interior M} = 0 := by
  constructor
  · intro h0
    exact ⟨measure_mono_null (fun _ hc => hc.1) h0, measure_mono_null (fun _ hc => hc.1) h0⟩
  · rintro ⟨hfr0, hint0⟩
    rw [infiniteReturns_null_iff_persistentPairs_null.1]
    refine measure_mono_null ?_ (measure_union_null hfr0 hint0)
    rintro c ⟨hinf, hpp⟩
    have hcM : c ∈ M := hinf.exceptional_mem.1
    by_cases hint : c ∈ interior M
    · exact Or.inr ⟨hinf, hpp, hint⟩
    · exact Or.inl ⟨hinf, hpp, ⟨subset_closure hcM, fun h => hint h⟩⟩

end

end MandelbrotArea.QuadTransferPersistentPairsFirstJumpLimitBridge
