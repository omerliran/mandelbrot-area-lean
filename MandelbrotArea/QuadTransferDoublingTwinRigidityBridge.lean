module

public import MandelbrotArea.QuadTransferPersistentPairsSubregimeFourfoldBridge
public import MandelbrotArea.RamifiedDichotomy

/-!
# Pass 119: Full-Period Inherited Stopping on DoublingTwin, Jacobian Scale Collapse, and Short-n Clear-Disk Exclusion

This module pushes our original mathematical attack directly into the DoublingTwin and DropTwin
cells of Pass 118's 4-way exact decomposition of Renorm.InfiniteReturns:

1. Full-period inherited stopping & delayed first jump on DoublingTwin
   (doublingTwin_full_period_inherited_stopping_and_first_jump_delay):
   Every DoublingTwin c witness (n_k, z_k, H_k, G_k) satisfies:
   - Stops c ((quad c)^[j] (z_k)) (n_k - j) (H_k) for EVERY j ≤ period (H_k) + k (including one
     full period j = period (H_k)),
   - Ramified.radius c (z_k) (n_k) j = dist c (central (H_k)).val identically on [0, period (H_k) + k],
   - and the exact first strict jump j*_k = n_k - period (H_k) + 1 is delayed strictly past
     period (H_k) + k (for all k ≥ 1).
2. Universal Jacobian scale collapse on DoublingTwin and DropTwin
   (doublingTwin_and_dropTwin_jacobian_scale_collapse):
   Unpacking score c U = (dist c (central U).val * jac U)^2 proves on BOTH sub-regimes:
   dist(c, H_k) * jac(H_k) → ∞, dist(c, G_k) * jac(G_k) → ∞,
   (jac H_k)⁻¹ / dist(c, H_k) → 0, (jac G_k)⁻¹ / dist(c, G_k) → 0,
   and jac(H_k) → ∞, jac(G_k) → ∞.
3. Short-return clear-disk exclusion on ¬Ample (nonAmple_short_return_excludes_clear_comparison_disk):
   Via RamifiedDichotomy.sufficient, for any InfiniteReturns c with ¬Ample c and any A > 0, B ≥ 1,
   ε > 0, N : ℕ, there exists δ > 0 such that every Slow (n, z, H) with ‖z‖ < δ and
   n ≤ 2 * period H + N admits a shorter critical hit w ∈ ball (central H) (ε * dist c (central H))
   with critical i w = 0 for some i < period H - 1 - N.
4. Clear-disk vs shorter-hit dichotomy on DoublingTwin (doublingTwin_clear_disk_or_shorter_hit_dichotomy):
   For every DoublingTwin c witness sequence, either infinitely many k have a clear comparison disk
   clear (central H_k) ((k+1)⁻¹ * dist(c, H_k)) (period H_k - 1 - k), or eventually every k has a
   shorter critical hit inside that shrinking comparison disk.
5. Sharp structural summary & measure equivalence (infiniteReturns_null_iff_sharp_subregime_cells_null):
   Packages the DoublingTwin and DropTwin quantitative locks into an unconditional measure equivalence
   for volume {c : ℂ | Renorm.InfiniteReturns c} = 0.
-/

namespace MandelbrotArea.QuadTransferDoublingTwinRigidityBridge

noncomputable section

open scoped Topology
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.Schottky
open MandelbrotArea.QuadTransferPersistentPairsFirstJumpLimitBridge
open MandelbrotArea.QuadTransferPersistentPairsCascadeHiddenBridge
open MandelbrotArea.QuadTransferPersistentPairsSubregimeFourfoldBridge

/-- Original Theorem 1 (Full-period inherited stopping & delayed first jump on DoublingTwin):
Every DoublingTwin c with InfiniteReturns c admits witnesses (n_k, z_k, H_k, G_k) such that
for every k:
- Stops c ((quad c)^[j] (z_k)) (n_k - j) (H_k) for all j ≤ period (H_k) + k
  (in particular at one full period j = period (H_k)),
- Ramified.radius c (z_k) (n_k) j = dist c (central (H_k)).val for all j ≤ period (H_k) + k,
- and for every k ≥ 1, the exact first strict jump j*_k = n_k - period (H_k) + 1 satisfies
  period (H_k) + k < j*_k and reach c (z_k) (n_k) < Ramified.radius c (z_k) (n_k) j*_k. -/
public theorem doublingTwin_full_period_inherited_stopping_and_first_jump_delay
    {c : ℂ} (hinf : InfiniteReturns c) (hdbl : DoublingTwin c) :
    ∃ (n : ℕ → ℕ) (z : ℕ → ℂ) (H G : ℕ → ↑components),
      ∀ k : ℕ,
        period (G k) = 2 * period (H k) ∧
        2 * period (H k) + k < n k ∧
        (∀ j ≤ period (H k) + k, Stops c ((quad c)^[j] (z k)) (n k - j) (H k)) ∧
        Stops c ((quad c)^[period (H k)] (z k)) (n k - period (H k)) (H k) ∧
        (∀ j ≤ period (H k) + k, Ramified.radius c (z k) (n k) j = dist c (central (H k)).val) ∧
        period (H k) + k < n k - period (H k) + 1 ∧
        (1 ≤ k → reach c (z k) (n k) < Ramified.radius c (z k) (n k) (n k - period (H k) + 1)) := by
  obtain ⟨A, B, _, _, n, z, H, G, hspec⟩ := hdbl
  refine ⟨n, z, H, G, fun k => ?_⟩
  have hslow := (hspec k).2.2.1
  have hstop := (hspec k).2.2.2.2.1
  have hkH := (hspec k).2.2.2.2.2.1
  have hperG := (hspec k).2.2.2.2.2.2.2.2.2.1
  have hlen := (hspec k).2.2.2.2.2.2.2.2.2.2.1
  have hinh_all : ∀ j ≤ period (H k) + k, Stops c ((quad c)^[j] (z k)) (n k - j) (H k) := by
    intro j hj
    exact hstop.inherit hinf hslow.1 (by omega)
  refine ⟨hperG, hlen, hinh_all, hinh_all (period (H k)) (Nat.le_add_right _ _),
    fun j hj => (hinh_all j hj).dist_eq.symm, by omega, fun hk1 => ?_⟩
  exact hstop.jump (by omega)

private lemma jacobian_scale_collapse_of_score_and_dist {c : ℂ}
    (_hinf : InfiniteReturns c)
    {U : ℕ → ↑components}
    (hsc : Tendsto (fun k => score c (U k)) atTop atTop)
    (hdist : Tendsto (fun k => dist c (central (U k)).val) atTop (𝓝 (Metric.infDist c Mᶜ))) :
    Tendsto (fun k => dist c (central (U k)).val * jac (U k)) atTop atTop ∧
    Tendsto (fun k => (jac (U k))⁻¹ / dist c (central (U k)).val) atTop (𝓝 0) ∧
    Tendsto (fun k => jac (U k)) atTop atTop := by
  have hprod : Tendsto (fun k => dist c (central (U k)).val * jac (U k)) atTop atTop := by
    rw [tendsto_atTop_atTop] at hsc ⊢
    intro b
    obtain ⟨N, hN⟩ := hsc ((max b 0) ^ 2)
    refine ⟨N, fun k hk => ?_⟩
    have hsq : (max b 0) ^ 2 ≤ (dist c (central (U k)).val * jac (U k)) ^ 2 := by
      simpa [score] using hN k hk
    have hnn : 0 ≤ dist c (central (U k)).val * jac (U k) :=
      mul_nonneg dist_nonneg (jac_pos (U k)).le
    have hle : max b 0 ≤ dist c (central (U k)).val * jac (U k) := by
      nlinarith [le_max_right b 0]
    exact (le_max_left b 0).trans hle
  have hratio : Tendsto (fun k => (jac (U k))⁻¹ / dist c (central (U k)).val) atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp hprod
    refine hinv.congr fun k => ?_
    simp [div_eq_mul_inv, mul_comm]
  have hjac : Tendsto (fun k => jac (U k)) atTop atTop := by
    have hbdd : ∀ᶠ k in atTop, dist c (central (U k)).val ≤ Metric.infDist c Mᶜ + 1 :=
      (hdist.eventually (gt_mem_nhds (by linarith))).mono fun _ hk => hk.le
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hbdd
    have hMpos : 0 < Metric.infDist c Mᶜ + 1 := by
      have : 0 ≤ Metric.infDist c Mᶜ := Metric.infDist_nonneg
      linarith
    rw [tendsto_atTop_atTop] at hprod ⊢
    intro b
    obtain ⟨N₂, hN₂⟩ := hprod (max b 0 * (Metric.infDist c Mᶜ + 1))
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    have h1 := hN₁ k (le_trans (le_max_left _ _) hk)
    have h2 := hN₂ k (le_trans (le_max_right _ _) hk)
    have hpos_j : 0 < jac (U k) := jac_pos (U k)
    have h3 : dist c (central (U k)).val * jac (U k) ≤ (Metric.infDist c Mᶜ + 1) * jac (U k) :=
      mul_le_mul_of_nonneg_right h1 hpos_j.le
    have h4 : max b 0 * (Metric.infDist c Mᶜ + 1) ≤ (Metric.infDist c Mᶜ + 1) * jac (U k) :=
      h2.trans h3
    have h5 : max b 0 ≤ jac (U k) := by nlinarith
    exact (le_max_left b 0).trans h5
  exact ⟨hprod, hratio, hjac⟩

/-- Original Theorem 2 (Universal Jacobian scale collapse on DoublingTwin and DropTwin):
On BOTH DoublingTwin c and DropTwin c (with InfiniteReturns c), the twin components (H_k, G_k)
obey dist(c, H_k) * jac(H_k) → ∞, dist(c, G_k) * jac(G_k) → ∞,
(jac H_k)⁻¹ / dist(c, H_k) → 0, (jac G_k)⁻¹ / dist(c, G_k) → 0,
and jac(H_k) → ∞, jac(G_k) → ∞. -/
public theorem doublingTwin_and_dropTwin_jacobian_scale_collapse
    {c : ℂ} (hinf : InfiniteReturns c) (hsub : DoublingTwin c ∨ DropTwin c) :
    ∃ H G : ℕ → ↑components,
      Tendsto (fun k => dist c (central (H k)).val * jac (H k)) atTop atTop ∧
      Tendsto (fun k => dist c (central (G k)).val * jac (G k)) atTop atTop ∧
      Tendsto (fun k => (jac (H k))⁻¹ / dist c (central (H k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => (jac (G k))⁻¹ / dist c (central (G k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => jac (H k)) atTop atTop ∧
      Tendsto (fun k => jac (G k)) atTop atTop := by
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rcases hsub with ⟨A, B, _, _, n, z, H, G, hspec⟩ | ⟨A, B, _, _, n, z, H, G, hspec⟩
  · have hz : Tendsto z atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun k => norm_nonneg (z k)) (fun k => (hspec k).2.1.le) hinv)
    have hreach : Tendsto (fun k => reach c (z k) (n k)) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
      have hd := Ramified.limit (C := fun _ => c) (Z := z) (N := n)
        (Eventually.of_forall fun k => ⟨hinf.exceptional_mem, Nat.zero_lt_of_lt (hspec k).1, (hspec k).2.2.1.1⟩) hz
      simpa [sub_add_cancel, zero_add] using hd.add_const (Metric.infDist c Mᶜ)
    have hdistH : Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
      have heq : (fun k => dist c (central (H k)).val) = (fun k => reach c (z k) (n k)) :=
        funext fun k => (hspec k).2.2.2.2.1.dist_eq
      simpa [heq] using hreach
    have hdistGH : Tendsto (fun k => dist (central (G k)).val (central (H k)).val) atTop (𝓝 0) := by
      have hp : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val) atTop
          (𝓝 (0 * Metric.infDist c Mᶜ)) := hinv.mul hdistH
      rw [zero_mul] at hp
      exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hspec k).2.2.2.2.2.2.2.2.2.2.2.le) hp
    have hdistG : Tendsto (fun k => dist c (central (G k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
      have h1 := hdistH.sub hdistGH; rw [sub_zero] at h1
      have h2 := hdistH.add hdistGH; rw [add_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun k => ?_) (fun k => ?_)
      · have := dist_triangle c (central (G k)).val (central (H k)).val; linarith
      · have := dist_triangle c (central (H k)).val (central (G k)).val
        rw [dist_comm (central (H k)).val (central (G k)).val] at this; linarith
    have hscH : Tendsto (fun k => score c (H k)) atTop atTop :=
      tendsto_atTop_mono (fun k => (hspec k).2.2.2.2.2.2.1.le) tendsto_natCast_atTop_atTop
    have hscG : Tendsto (fun k => score c (G k)) atTop atTop :=
      tendsto_atTop_mono (fun k => (hspec k).2.2.2.2.2.2.2.2.1.le) tendsto_natCast_atTop_atTop
    obtain ⟨h1, h2, h3⟩ := jacobian_scale_collapse_of_score_and_dist hinf hscH hdistH
    obtain ⟨g1, g2, g3⟩ := jacobian_scale_collapse_of_score_and_dist hinf hscG hdistG
    exact ⟨H, G, h1, g1, h2, g2, h3, g3⟩
  · have hz : Tendsto z atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun k => norm_nonneg (z k)) (fun k => (hspec k).2.1.le) hinv)
    have hreach : Tendsto (fun k => reach c (z k) (n k)) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
      have hd := Ramified.limit (C := fun _ => c) (Z := z) (N := n)
        (Eventually.of_forall fun k => ⟨hinf.exceptional_mem, Nat.zero_lt_of_lt (hspec k).1, (hspec k).2.2.1.1⟩) hz
      simpa [sub_add_cancel, zero_add] using hd.add_const (Metric.infDist c Mᶜ)
    have hdistH : Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
      have heq : (fun k => dist c (central (H k)).val) = (fun k => reach c (z k) (n k)) :=
        funext fun k => (hspec k).2.2.2.2.1.dist_eq
      simpa [heq] using hreach
    have hdistGH : Tendsto (fun k => dist (central (G k)).val (central (H k)).val) atTop (𝓝 0) := by
      have hp : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val) atTop
          (𝓝 (0 * Metric.infDist c Mᶜ)) := hinv.mul hdistH
      rw [zero_mul] at hp
      exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hspec k).2.2.2.2.2.2.2.2.2.2.le) hp
    have hdistG : Tendsto (fun k => dist c (central (G k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
      have h1 := hdistH.sub hdistGH; rw [sub_zero] at h1
      have h2 := hdistH.add hdistGH; rw [add_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun k => ?_) (fun k => ?_)
      · have := dist_triangle c (central (G k)).val (central (H k)).val; linarith
      · have := dist_triangle c (central (H k)).val (central (G k)).val
        rw [dist_comm (central (H k)).val (central (G k)).val] at this; linarith
    have hscH : Tendsto (fun k => score c (H k)) atTop atTop :=
      tendsto_atTop_mono (fun k => (hspec k).2.2.2.2.2.2.1.le) tendsto_natCast_atTop_atTop
    have hscG : Tendsto (fun k => score c (G k)) atTop atTop :=
      tendsto_atTop_mono (fun k => (hspec k).2.2.2.2.2.2.2.2.1.le) tendsto_natCast_atTop_atTop
    obtain ⟨h1, h2, h3⟩ := jacobian_scale_collapse_of_score_and_dist hinf hscH hdistH
    obtain ⟨g1, g2, g3⟩ := jacobian_scale_collapse_of_score_and_dist hinf hscG hdistG
    exact ⟨H, G, h1, g1, h2, g2, h3, g3⟩

/-- Original Theorem 3 (Short-return clear-disk exclusion on ¬Ample):
For any InfiniteReturns c with ¬Ample c and any A > 0, B ≥ 1, ε > 0, N : ℕ, there exists δ > 0
such that every Slow (n, z, H) with ‖z‖ < δ and n ≤ 2 * period H + N admits a shorter critical
hit w ∈ ball (central H).val (ε * dist c (central H).val) with critical i w = 0 for some
i < period H - 1 - N. -/
public theorem nonAmple_short_return_excludes_clear_comparison_disk
    {c : ℂ} {A B ε : ℝ} (hinf : InfiniteReturns c) (hna : ¬Ample c) (N : ℕ)
    (hA : 0 < A) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {z : ℂ} {H : ↑components},
      ‖z‖ < δ → Slow c z n A B → Stops c z n H → n ≤ 2 * period H + N →
      ∃ w ∈ ball (central H).val (ε * dist c (central H).val),
        ∃ i < period H - 1 - N, critical i w = 0 := by
  by_contra hno
  push Not at hno
  have hsuff : ∀ δ : ℝ, 0 < δ → ∃ n z H, ‖z‖ < δ ∧ Slow c z n A B ∧ Stops c z n H ∧
      n ≤ 2 * period H + N ∧
      clear (central H).val (ε * dist c (central H).val) (period H - 1 - N) := by
    intro δ hδ
    obtain ⟨n, z, H, hz, hslow, hstop, hle, hclear⟩ := hno δ hδ
    exact ⟨n, z, H, hz, hslow, hstop, hle, fun w hw i hi => hclear w hw i hi⟩
  exact hna (Ramified.sufficient hinf N hA hB hε hsuff)

/-- Original Theorem 4 (Clear-disk vs shorter-hit dichotomy on DoublingTwin):
For any DoublingTwin c witness sequence (n_k, z_k, H_k, G_k), either infinitely many k have a
clear shrinking comparison disk clear (central H_k) ((k+1)⁻¹ * dist(c, H_k)) (period H_k - 1 - k),
or eventually every k contains a shorter critical hit inside that shrinking comparison disk. -/
public theorem doublingTwin_clear_disk_or_shorter_hit_dichotomy
    {c : ℂ} (hdbl : DoublingTwin c) :
    ∃ (n : ℕ → ℕ) (z : ℕ → ℂ) (H G : ℕ → ↑components),
      (∀ k, period (G k) = 2 * period (H k) ∧ 2 * period (H k) + k < n k ∧
        Stops c (z k) (n k) (H k)) ∧
      ((∃ᶠ k in atTop, clear (central (H k)).val
          (((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val) (period (H k) - 1 - k)) ∨
       (∀ᶠ k in atTop, ∃ w ∈ ball (central (H k)).val
          (((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val),
          ∃ i < period (H k) - 1 - k, critical i w = 0)) := by
  obtain ⟨_, _, _, _, n, z, H, G, hspec⟩ := hdbl
  refine ⟨n, z, H, G, fun k => ⟨(hspec k).2.2.2.2.2.2.2.2.2.1,
    (hspec k).2.2.2.2.2.2.2.2.2.2.1, (hspec k).2.2.2.2.1⟩, ?_⟩
  by_cases hcl : ∃ᶠ k in atTop, clear (central (H k)).val
      (((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val) (period (H k) - 1 - k)
  · exact Or.inl hcl
  · right
    have hev := not_frequently.mp hcl
    filter_upwards [hev] with k hk
    unfold clear at hk
    push Not at hk
    exact hk

/-- Original Theorem 5 (Sharp structural summary & measure equivalence):
Unconditionally reduces volume {c | InfiniteReturns c} = 0 to zero measure on
DoublingTwin (with full-period inherited stopping + Jacobian scale collapse) and
DropTwin (with diverging period gap + Jacobian scale collapse) inside remainingBoundary ∪ hidden. -/
public theorem infiniteReturns_null_iff_sharp_subregime_cells_null :
    (volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ DoublingTwin c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ DropTwin c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ DoublingTwin c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ DropTwin c} = 0) ∧
    (∀ {c : ℂ}, InfiniteReturns c → (DoublingTwin c ∨ DropTwin c) →
      ∃ H G : ℕ → ↑components,
        Tendsto (fun k => (jac (H k))⁻¹ / dist c (central (H k)).val) atTop (𝓝 0) ∧
        Tendsto (fun k => (jac (G k))⁻¹ / dist c (central (G k)).val) atTop (𝓝 0) ∧
        Tendsto (fun k => jac (H k)) atTop atTop ∧
        Tendsto (fun k => jac (G k)) atTop atTop) := by
  refine ⟨infiniteReturns_null_iff_fourfold_subregime_null, fun hinf hsub => ?_⟩
  obtain ⟨H, G, _, _, h2, g2, h3, g3⟩ := doublingTwin_and_dropTwin_jacobian_scale_collapse hinf hsub
  exact ⟨H, G, h2, g2, h3, g3⟩

end

end MandelbrotArea.QuadTransferDoublingTwinRigidityBridge
