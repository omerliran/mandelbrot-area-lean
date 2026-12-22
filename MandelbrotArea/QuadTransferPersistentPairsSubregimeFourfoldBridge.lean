module

public import MandelbrotArea.QuadTransferPersistentPairsCascadeHiddenBridge
public import MandelbrotArea.QuadTransferInteriorDeepReturnBridge

/-!
# Pass 118: Exact Sub-Regime Decomposition (DoublingTwin vs DropTwin) and 4-Way Measure Split of InfiniteReturns

This module refines our original mathematical attack on Renorm.InfiniteReturns c ∧ FullPull.PersistentPairs c
by splitting PersistentPairs into its two intrinsic dynamical sub-regimes and combining them with
Pass 117's remainingBoundary / hidden decomposition and Pass 69's maximal-radius interior derivative pinch:

1. Sub-regime definitions & pigeonhole dichotomy (persistentPairs_subregime_dichotomy):
   Defines DoublingTwin c (infinitely many period-doubling twins period G_k = 2 * period H_k with
   2 * period H_k + k < n_k) and DropTwin c (infinitely many period-drop twins period G_k + k < period H_k),
   and proves every c ∈ coreExceptional with InfiniteReturns c satisfies DoublingTwin c ∨ DropTwin c.
2. Unbounded exact-plateau lock on DoublingTwin (doublingTwin_exact_unbounded_plateau_lock):
   Every witness (n_k, z_k, H_k, G_k) of DoublingTwin c has exact equality
   radius c (z_k) (n_k) j = reach c (z_k) (n_k) for all j ≤ period (H_k) + k (hence all j ≤ 2 * k),
   with dist c (central H_k) → infDist c Mᶜ, dist c (central G_k) → infDist c Mᶜ,
   and super-linear twin collapse dist(G_k, H_k) / dist(c, H_k) → 0.
3. Diverging period-gap & terminal-component lock on DropTwin
   (dropTwin_diverging_period_gap_and_terminal_lock):
   Every witness sequence of DropTwin c has diverging period gap period (H_k) - period (G_k) → ∞,
   diverging periods/scores, super-linear twin collapse, and terminal stopping components H*_k
   satisfying dist c (central H*_k) → infDist c Mᶜ and dist(c, H*_k) / dist(c, H_k) → 1.
4. Maximal-radius R₀ = infDist c Mᶜ interior pinch + sub-regime synthesis
   (hidden_persistentPairs_deep_return_pinch_and_subregime):
   On hidden ∩ coreExceptional ∩ InfiniteReturns, proves ball c (infDist c Mᶜ) ⊆ M directly,
   giving ‖deriv (critical (n + 1)) c - 1‖ ≤ (8 / infDist c Mᶜ) * ‖critical n c‖ for all n,
   universal (1/2, 3/2) deep-return pinch at ‖critical n c‖ < infDist c Mᶜ / 16,
   DoublingTwin c ∨ DropTwin c, and sphere twin accumulation at w ∈ sphere c (infDist c Mᶜ).
5. Unconditional 4-way exact measure split (infiniteReturns_null_iff_fourfold_subregime_null):
   volume {c : ℂ | Renorm.InfiniteReturns c} = 0 is unconditionally equivalent to zero measure on
   all four cells {remainingBoundary, Periods.hidden} × {DoublingTwin, DropTwin}.
-/

namespace MandelbrotArea.QuadTransferPersistentPairsSubregimeFourfoldBridge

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
open MandelbrotArea.QuadTransferPersistentPairsFirstJumpLimitBridge
open MandelbrotArea.QuadTransferPersistentPairsCascadeHiddenBridge

/-- Period-doubling twin sub-regime of PersistentPairs:
uniform Slow (A, B) witness sequence with period (G_k) = 2 * period (H_k) and 2 * period (H_k) + k < n_k. -/
@[expose] public def DoublingTwin (c : ℂ) : Prop :=
  ∃ (A B : ℝ), 0 < A ∧ 1 ≤ B ∧
    ∃ (n : ℕ → ℕ) (z : ℕ → ℂ) (H G : ℕ → ↑components),
      ∀ k : ℕ,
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
          ((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val

/-- Strict period-drop twin sub-regime of PersistentPairs:
uniform Slow (A, B) witness sequence with period (G_k) + k < period (H_k). -/
@[expose] public def DropTwin (c : ℂ) : Prop :=
  ∃ (A B : ℝ), 0 < A ∧ 1 ≤ B ∧
    ∃ (n : ℕ → ℕ) (z : ℕ → ℂ) (H G : ℕ → ↑components),
      ∀ k : ℕ,
        k < n k ∧
        ‖z k‖ < ((k : ℝ) + 1)⁻¹ ∧
        Slow c (z k) (n k) A B ∧
        Both c (z k) (n k) k (((k : ℝ) + 1)⁻¹) ∧
        Stops c (z k) (n k) (H k) ∧
        k < period (H k) ∧
        (k : ℝ) < score c (H k) ∧
        k < period (G k) ∧
        (k : ℝ) < score c (G k) ∧
        period (G k) + k < period (H k) ∧
        dist (central (G k)).val (central (H k)).val <
          ((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val

private lemma both_mono {c z : ℂ} {n N₁ N₂ : ℕ} {ε₁ ε₂ : ℝ}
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
    refine ⟨hlo, le_trans hhi ?_⟩
    have hreach_nn : 0 ≤ reach c z n := by
      have : 0 ≤ dist c (central H).val := dist_nonneg
      rwa [hstop.dist_eq] at this
    exact mul_le_mul_of_nonneg_right (by linarith) hreach_nn

private lemma inv_succ_anti {k m : ℕ} (h : k ≤ m) :
    ((m : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkm : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  exact inv_anti₀ hk hkm

private lemma extract_subseq_of_frequently {P : ℕ → Prop}
    (hf : ∃ᶠ m in atTop, P m) :
    ∃ φ : ℕ → ℕ, (∀ k, k ≤ φ k) ∧ ∀ k, P (φ k) := by
  have hex : ∀ k : ℕ, ∃ m, k ≤ m ∧ P m := fun k => frequently_atTop.mp hf k
  choose φ hφ using hex
  exact ⟨φ, fun k => (hφ k).1, fun k => (hφ k).2⟩

/-- Original Theorem 1 (Pigeonhole sub-regime dichotomy):
Every c with InfiniteReturns c and FullPull.PersistentPairs c belongs to DoublingTwin c ∨ DropTwin c. -/
public theorem persistentPairs_subregime_dichotomy
    {c : ℂ} (_hinf : InfiniteReturns c) (hpp : FullPull.PersistentPairs c) :
    DoublingTwin c ∨ DropTwin c := by
  obtain ⟨A, B, hA, hB, hall⟩ := hpp
  have hex : ∀ k : ℕ, ∃ (nk : ℕ) (zk : ℂ) (Hk Gk : ↑components),
      k < nk ∧ ‖zk‖ < ((k : ℝ) + 1)⁻¹ ∧ Slow c zk nk A B ∧
      Both c zk nk k (((k : ℝ) + 1)⁻¹) ∧ Stops c zk nk Hk ∧
      k < period Hk ∧ (k : ℝ) < score c Hk ∧ k < period Gk ∧ (k : ℝ) < score c Gk ∧
      (period Gk + k < period Hk ∨ (period Gk = 2 * period Hk ∧ 2 * period Hk + k < nk)) ∧
      dist (central Gk).val (central Hk).val < ((k : ℝ) + 1)⁻¹ * dist c (central Hk).val := by
    intro k
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨nk, zk, _, hzk, hslow, hboth⟩ := hall k (((k : ℝ) + 1)⁻¹) (((k : ℝ) + 1)⁻¹) hpos hpos
    have hboth' := hboth
    obtain ⟨hk_n, ⟨Hk, hstop, hkH, hscH, Gk, hkG, hscG, hbr, hdist⟩, _⟩ := hboth
    exact ⟨nk, zk, Hk, Gk, hk_n, hzk, hslow, hboth', hstop, hkH, hscH, hkG, hscG, hbr, hdist⟩
  choose n z H G hspec using hex
  by_cases hdbl : ∃ᶠ m in atTop, period (G m) = 2 * period (H m) ∧ 2 * period (H m) + m < n m
  · left
    obtain ⟨φ, hφ_ge, hφ_dbl⟩ := extract_subseq_of_frequently hdbl
    refine ⟨A, B, hA, hB, n ∘ φ, z ∘ φ, H ∘ φ, G ∘ φ, fun k => ?_⟩
    have hs := hspec (φ k)
    have hinv := inv_succ_anti (hφ_ge k)
    have hcast : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_ge k)
    refine ⟨lt_of_le_of_lt (hφ_ge k) hs.1,
      lt_of_lt_of_le hs.2.1 hinv,
      hs.2.2.1,
      both_mono (hφ_ge k) hinv hs.2.2.2.1,
      hs.2.2.2.2.1,
      lt_of_le_of_lt (hφ_ge k) hs.2.2.2.2.2.1,
      lt_of_le_of_lt hcast hs.2.2.2.2.2.2.1,
      lt_of_le_of_lt (hφ_ge k) hs.2.2.2.2.2.2.2.1,
      lt_of_le_of_lt hcast hs.2.2.2.2.2.2.2.2.1,
      (hφ_dbl k).1,
      lt_of_le_of_lt (Nat.add_le_add_left (hφ_ge k) _) (hφ_dbl k).2,
      lt_of_lt_of_le hs.2.2.2.2.2.2.2.2.2.2 (mul_le_mul_of_nonneg_right hinv dist_nonneg)⟩
  · right
    have hev : ∀ᶠ m in atTop, ¬ (period (G m) = 2 * period (H m) ∧ 2 * period (H m) + m < n m) :=
      not_frequently.mp hdbl
    have hdrop_ev : ∀ᶠ m in atTop, period (G m) + m < period (H m) := by
      filter_upwards [hev] with m hm
      rcases (hspec m).2.2.2.2.2.2.2.2.2.1 with hdrop | hd
      · exact hdrop
      · exact (hm hd).elim
    obtain ⟨φ, hφ_ge, hφ_drop⟩ := extract_subseq_of_frequently hdrop_ev.frequently
    refine ⟨A, B, hA, hB, n ∘ φ, z ∘ φ, H ∘ φ, G ∘ φ, fun k => ?_⟩
    have hs := hspec (φ k)
    have hinv := inv_succ_anti (hφ_ge k)
    have hcast : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_ge k)
    refine ⟨lt_of_le_of_lt (hφ_ge k) hs.1,
      lt_of_lt_of_le hs.2.1 hinv,
      hs.2.2.1,
      both_mono (hφ_ge k) hinv hs.2.2.2.1,
      hs.2.2.2.2.1,
      lt_of_le_of_lt (hφ_ge k) hs.2.2.2.2.2.1,
      lt_of_le_of_lt hcast hs.2.2.2.2.2.2.1,
      lt_of_le_of_lt (hφ_ge k) hs.2.2.2.2.2.2.2.1,
      lt_of_le_of_lt hcast hs.2.2.2.2.2.2.2.2.1,
      lt_of_le_of_lt (Nat.add_le_add_left (hφ_ge k) _) (hφ_drop k),
      lt_of_lt_of_le hs.2.2.2.2.2.2.2.2.2.2 (mul_le_mul_of_nonneg_right hinv dist_nonneg)⟩

/-- Original Theorem 2 (Unbounded exact-plateau lock on DoublingTwin):
Every DoublingTwin c with InfiniteReturns c admits witnesses (n_k, z_k, H_k, G_k) with
exact equality radius c (z_k) (n_k) j = reach c (z_k) (n_k) for all j ≤ period (H_k) + k
(hence all j ≤ 2 * k), period (G_k) = 2 * period (H_k), dist(c, H_k) → infDist c Mᶜ,
dist(c, G_k) → infDist c Mᶜ, and super-linear twin collapse dist(G_k, H_k) / dist(c, H_k) → 0. -/
public theorem doublingTwin_exact_unbounded_plateau_lock
    {c : ℂ} (hinf : InfiniteReturns c) (hdbl : DoublingTwin c) :
    ∃ (n : ℕ → ℕ) (z : ℕ → ℂ) (H G : ℕ → ↑components),
      (∀ k, period (G k) = 2 * period (H k) ∧
        (∀ j ≤ period (H k) + k, Ramified.radius c (z k) (n k) j = reach c (z k) (n k)) ∧
        (∀ j ≤ 2 * k, Ramified.radius c (z k) (n k) j = reach c (z k) (n k))) ∧
      Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) ∧
      Tendsto (fun k => dist c (central (G k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) ∧
      Tendsto (fun k => dist (central (G k)).val (central (H k)).val /
        dist c (central (H k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => period (H k)) atTop atTop := by
  obtain ⟨A, B, _, _, n, z, H, G, hspec⟩ := hdbl
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hz_tend : Tendsto z atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun k => norm_nonneg (z k)) (fun k => (hspec k).2.1.le) hinv)
  have hreach_diff : Tendsto (fun k => reach c (z k) (n k) - Metric.infDist c Mᶜ) atTop (𝓝 0) := by
    refine Ramified.limit (C := fun _ => c) (Z := z) (N := n) ?_ hz_tend
    exact Eventually.of_forall fun k =>
      ⟨hinf.exceptional_mem, Nat.zero_lt_of_lt (hspec k).1, (hspec k).2.2.1.1⟩
  have hdistH : Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have hreach : Tendsto (fun k => reach c (z k) (n k)) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
      simpa [sub_add_cancel, zero_add] using hreach_diff.add_const (Metric.infDist c Mᶜ)
    have heq : (fun k => dist c (central (H k)).val) = (fun k => reach c (z k) (n k)) :=
      funext fun k => (hspec k).2.2.2.2.1.dist_eq
    simpa [heq] using hreach
  have hdistGH : Tendsto (fun k => dist (central (G k)).val (central (H k)).val) atTop (𝓝 0) := by
    have hprod : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val) atTop
        (𝓝 (0 * Metric.infDist c Mᶜ)) := hinv.mul hdistH
    rw [zero_mul] at hprod
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hspec k).2.2.2.2.2.2.2.2.2.2.2.le) hprod
  have hdistG : Tendsto (fun k => dist c (central (G k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have h1 := hdistH.sub hdistGH
    have h2 := hdistH.add hdistGH
    rw [sub_zero] at h1
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun k => ?_) (fun k => ?_)
    · have := dist_triangle c (central (G k)).val (central (H k)).val; linarith
    · have := dist_triangle c (central (H k)).val (central (G k)).val
      rw [dist_comm (central (H k)).val (central (G k)).val] at this; linarith
  have hratio : Tendsto (fun k => dist (central (G k)).val (central (H k)).val /
      dist c (central (H k)).val) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => div_nonneg dist_nonneg dist_nonneg) (fun k => ?_) hinv
    have hpos : 0 < dist c (central (H k)).val := by
      rw [(hspec k).2.2.2.2.1.dist_eq]
      exact Ramified.positive hinf (Nat.zero_lt_of_lt (hspec k).1) (hspec k).2.2.1.1
    exact (div_le_iff₀ hpos).mpr (hspec k).2.2.2.2.2.2.2.2.2.2.2.le
  have hplat : ∀ k, period (G k) = 2 * period (H k) ∧
      (∀ j ≤ period (H k) + k, Ramified.radius c (z k) (n k) j = reach c (z k) (n k)) ∧
      (∀ j ≤ 2 * k, Ramified.radius c (z k) (n k) j = reach c (z k) (n k)) := by
    intro k
    have h := persistentPairs_period_doubling_forces_exact_plateau hinf
      (hspec k).2.2.1 (hspec k).2.2.2.2.1 (hspec k).2.2.2.2.2.1
      ⟨(hspec k).2.2.2.2.2.2.2.2.2.1, (hspec k).2.2.2.2.2.2.2.2.2.2.1⟩
    exact ⟨(hspec k).2.2.2.2.2.2.2.2.2.1, h.2.1, h.2.2⟩
  have hperH : Tendsto (fun k => period (H k)) atTop atTop :=
    tendsto_atTop_mono (fun k => (hspec k).2.2.2.2.2.1.le) tendsto_id
  exact ⟨n, z, H, G, hplat, hdistH, hdistG, hratio, hperH⟩

/-- Original Theorem 3 (Diverging period-gap & terminal-component lock on DropTwin):
Every DropTwin c with InfiniteReturns c admits witnesses (n_k, z_k, H_k, G_k, H*_k) with
diverging period gap period (H_k) - period (G_k) → ∞, super-linear twin collapse,
and terminal components H*_k stopping ((quad c)^[k] (z_k), n_k - k) with
dist(c, H*_k) → infDist c Mᶜ and dist(c, H*_k) / dist(c, H_k) → 1. -/
public theorem dropTwin_diverging_period_gap_and_terminal_lock
    {c : ℂ} (hinf : InfiniteReturns c) (hdrop : DropTwin c) :
    ∃ (n : ℕ → ℕ) (z : ℕ → ℂ) (H G Hstar : ℕ → ↑components),
      Tendsto (fun k => period (H k) - period (G k)) atTop atTop ∧
      Tendsto (fun k => period (G k)) atTop atTop ∧
      Tendsto (fun k => dist (central (G k)).val (central (H k)).val /
        dist c (central (H k)).val) atTop (𝓝 0) ∧
      (∀ k, Stops c ((quad c)^[k] (z k)) (n k - k) (Hstar k) ∧
        period (Hstar k) ≤ n k - k ∧ period (Hstar k) ≤ period (H k)) ∧
      Tendsto (fun k => dist c (central (Hstar k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) ∧
      Tendsto (fun k => dist c (central (Hstar k)).val / dist c (central (H k)).val) atTop (𝓝 1) := by
  obtain ⟨A, B, _, _, n, z, H, G, hspec⟩ := hdrop
  have hex : ∀ k : ℕ, ∃ Hsk : ↑components,
      Stops c ((quad c)^[k] (z k)) (n k - k) Hsk ∧
      period Hsk ≤ n k - k ∧
      period Hsk ≤ period (H k) ∧
      dist c (central (H k)).val ≤ dist c (central Hsk).val ∧
      dist c (central Hsk).val ≤ (1 + ((k : ℝ) + 1)⁻¹) * dist c (central (H k)).val := by
    intro k
    have hkn := (hspec k).1
    have hslow := (hspec k).2.2.1
    have hboth := (hspec k).2.2.2.1
    have hstop := (hspec k).2.2.2.2.1
    rcases persistentPairs_exact_plateau_or_annular_step_at_N hinf hslow hboth hstop with
      ⟨hper_le, _⟩ | ⟨_, _, _, Hsk, _, hstop_k, hper_lt, hper_nN, hdist_lt, hdist_ub, _⟩
    · have hstop_k : Stops c ((quad c)^[k] (z k)) (n k - k) (H k) :=
        hstop.inherit hinf hslow.1 (by omega)
      have hinv_nn : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
      exact ⟨H k, hstop_k, hper_le, le_rfl, le_rfl,
        le_mul_of_one_le_left dist_nonneg (by linarith)⟩
    · exact ⟨Hsk, hstop_k, hper_nN, hper_lt.le, hdist_lt.le, hdist_ub⟩
  choose Hstar hHstar using hex
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hz_tend : Tendsto z atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun k => norm_nonneg (z k)) (fun k => (hspec k).2.1.le) hinv)
  have hreach_diff : Tendsto (fun k => reach c (z k) (n k) - Metric.infDist c Mᶜ) atTop (𝓝 0) := by
    refine Ramified.limit (C := fun _ => c) (Z := z) (N := n) ?_ hz_tend
    exact Eventually.of_forall fun k =>
      ⟨hinf.exceptional_mem, Nat.zero_lt_of_lt (hspec k).1, (hspec k).2.2.1.1⟩
  have hdistH : Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have hreach : Tendsto (fun k => reach c (z k) (n k)) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
      simpa [sub_add_cancel, zero_add] using hreach_diff.add_const (Metric.infDist c Mᶜ)
    have heq : (fun k => dist c (central (H k)).val) = (fun k => reach c (z k) (n k)) :=
      funext fun k => (hspec k).2.2.2.2.1.dist_eq
    simpa [heq] using hreach
  have hdistHs : Tendsto (fun k => dist c (central (Hstar k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have h1p : Tendsto (fun k : ℕ => (1 + ((k : ℝ) + 1)⁻¹) * dist c (central (H k)).val) atTop
        (𝓝 ((1 + 0) * Metric.infDist c Mᶜ)) := (tendsto_const_nhds.add hinv).mul hdistH
    rw [add_zero, one_mul] at h1p
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hdistH h1p
      (fun k => (hHstar k).2.2.2.1) (fun k => (hHstar k).2.2.2.2)
  have hratio_Hs : Tendsto (fun k => dist c (central (Hstar k)).val / dist c (central (H k)).val)
      atTop (𝓝 1) := by
    have h1p : Tendsto (fun k : ℕ => 1 + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at h1p
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1p (fun k => ?_) (fun k => ?_)
    · have hpos : 0 < dist c (central (H k)).val := by
        rw [(hspec k).2.2.2.2.1.dist_eq]
        exact Ramified.positive hinf (Nat.zero_lt_of_lt (hspec k).1) (hspec k).2.2.1.1
      exact (one_le_div hpos).mpr (hHstar k).2.2.2.1
    · have hpos : 0 < dist c (central (H k)).val := by
        rw [(hspec k).2.2.2.2.1.dist_eq]
        exact Ramified.positive hinf (Nat.zero_lt_of_lt (hspec k).1) (hspec k).2.2.1.1
      exact (div_le_iff₀ hpos).mpr (hHstar k).2.2.2.2
  have hratio_GH : Tendsto (fun k => dist (central (G k)).val (central (H k)).val /
      dist c (central (H k)).val) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => div_nonneg dist_nonneg dist_nonneg) (fun k => ?_) hinv
    have hpos : 0 < dist c (central (H k)).val := by
      rw [(hspec k).2.2.2.2.1.dist_eq]
      exact Ramified.positive hinf (Nat.zero_lt_of_lt (hspec k).1) (hspec k).2.2.1.1
    exact (div_le_iff₀ hpos).mpr (hspec k).2.2.2.2.2.2.2.2.2.2.le
  have hgap : Tendsto (fun k => period (H k) - period (G k)) atTop atTop :=
    tendsto_atTop_mono (fun k => by have := (hspec k).2.2.2.2.2.2.2.2.2.1; dsimp [id]; omega) tendsto_id
  have hperG : Tendsto (fun k => period (G k)) atTop atTop :=
    tendsto_atTop_mono (fun k => (hspec k).2.2.2.2.2.2.2.1.le) tendsto_id
  exact ⟨n, z, H, G, Hstar, hgap, hperG, hratio_GH,
    fun k => ⟨(hHstar k).1, (hHstar k).2.1, (hHstar k).2.2.1⟩, hdistHs, hratio_Hs⟩

/-- Original Theorem 4 (Maximal-radius R₀ = infDist c Mᶜ interior pinch + sub-regime synthesis):
For every c ∈ Periods.hidden ∩ coreExceptional with InfiniteReturns c, setting R₀ := infDist c Mᶜ > 0:
- ball c R₀ ⊆ M,
- ∀ n, ‖deriv (critical (n + 1)) c - 1‖ ≤ (8 / R₀) * ‖critical n c‖,
- at every deep return ‖critical n c‖ < R₀ / 16, the universal (1/2, 3/2) derivative and
  reciprocal-sum pinch holds,
- DoublingTwin c ∨ DropTwin c holds, and
- there exists w ∈ sphere c R₀ approached simultaneously by twin diverging-period/score centers. -/
public theorem hidden_persistentPairs_deep_return_pinch_and_subregime
    {c : ℂ} (hinf : InfiniteReturns c) (hcore : c ∈ coreExceptional) (hh : c ∈ Periods.hidden) :
    let R₀ := Metric.infDist c Mᶜ
    0 < R₀ ∧
    ball c R₀ ⊆ M ∧
    (∀ n : ℕ, ‖deriv (critical (n + 1)) c - 1‖ ≤ (8 / R₀) * ‖critical n c‖) ∧
    (∀ n : ℕ, ‖critical n c‖ < R₀ / 16 →
      1 / 2 < ‖deriv (critical (n + 1)) c‖ ∧
      ‖deriv (critical (n + 1)) c‖ < 3 / 2 ∧
      1 / (2 * ‖dyn c (n + 1)‖) < ‖∑ j ∈ Finset.range (n + 2), (dyn c j)⁻¹‖ ∧
      ‖∑ j ∈ Finset.range (n + 2), (dyn c j)⁻¹‖ < 3 / (2 * ‖dyn c (n + 1)‖)) ∧
    (DoublingTwin c ∨ DropTwin c) ∧
    (∃ w ∈ Metric.sphere c R₀,
      ∃ H G : ℕ → ↑components,
        Tendsto (fun m => (central (H m)).val) atTop (𝓝 w) ∧
        Tendsto (fun m => (central (G m)).val) atTop (𝓝 w)) := by
  intro R₀
  have hcomb := persistentPairs_hidden_sphere_twin_and_deriv_cap hinf hcore hh
  have hR₀_pos : 0 < R₀ := hcomb.1
  have hball : ball c R₀ ⊆ M := by
    intro w hw
    by_contra hw_notM
    have hle : R₀ ≤ dist c w := Metric.infDist_le_dist_of_mem hw_notM
    have hlt : dist c w < R₀ := by simpa [Metric.mem_ball, dist_comm] using hw
    linarith
  obtain ⟨w, hw_sph, H, G, hHt, hGt, _, _, _, _⟩ := hcomb.2.2
  exact ⟨hR₀_pos, hball,
    fun n => deriv_critical_succ_sub_one_le_of_interior n hR₀_pos hball,
    fun n hdeep => interior_deep_return_deriv_and_sum_universal_pinch hinf hR₀_pos hball hdeep,
    persistentPairs_subregime_dichotomy hinf (infiniteReturns_null_iff_persistentPairs_null.2.1 hcore hinf),
    ⟨w, hw_sph, H, G, hHt, hGt⟩⟩

/-- Original Theorem 5 (Unconditional 4-way exact measure split of the main goal):
volume {c : ℂ | Renorm.InfiniteReturns c} = 0 is unconditionally equivalent to zero measure on
all four cells {remainingBoundary, Periods.hidden} × {DoublingTwin, DropTwin}. -/
public theorem infiniteReturns_null_iff_fourfold_subregime_null :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ DoublingTwin c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ DropTwin c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ DoublingTwin c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ DropTwin c} = 0 := by
  constructor
  · intro h0
    exact ⟨measure_mono_null (fun _ hc => hc.1) h0,
      measure_mono_null (fun _ hc => hc.1) h0,
      measure_mono_null (fun _ hc => hc.1) h0,
      measure_mono_null (fun _ hc => hc.1) h0⟩
  · rintro ⟨hrd, hrp, hhd, hhp⟩
    rw [infiniteReturns_null_iff_remainingBoundary_and_hidden_persistentPairs_null.2]
    constructor
    · refine measure_mono_null
        (t := {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ DoublingTwin c} ∪
          {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ DropTwin c})
        ?_ (measure_union_null hrd hrp)
      rintro c ⟨hinf, hpp, hrem⟩
      rcases persistentPairs_subregime_dichotomy hinf hpp with hd | hp
      · exact Or.inl ⟨hinf, hrem, hd⟩
      · exact Or.inr ⟨hinf, hrem, hp⟩
    · refine measure_mono_null
        (t := {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ DoublingTwin c} ∪
          {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ DropTwin c})
        ?_ (measure_union_null hhd hhp)
      rintro c ⟨hinf, hpp, hh⟩
      rcases persistentPairs_subregime_dichotomy hinf hpp with hd | hp
      · exact Or.inl ⟨hinf, hh, hd⟩
      · exact Or.inr ⟨hinf, hh, hp⟩

end

end MandelbrotArea.QuadTransferPersistentPairsSubregimeFourfoldBridge
