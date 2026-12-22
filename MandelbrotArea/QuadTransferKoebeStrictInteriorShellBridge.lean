module

public import MandelbrotArea.QuadTransferKoebeGainMarginBridge
public import MandelbrotArea.QuadTransferProductCopyHiddenSingleBranchBridge
public import MandelbrotArea.QuadTransferInfDynDichotomyBridge
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Pass 136: Strict-Interior vs Boundary-Hugging Macroscopic-Window Dichotomy, Target/ProductCopy/InfDyn Lock on Cell 1, and Cauchy-Schwarz / Not-Ample Score-Counting Barriers on Cell 3

Building directly on Pass 135 (QuadTransferKoebeGainMarginBridge.lean):

1. **Original Theorem 1 (macroscopicWindowPeer_strict_interior_or_boundary_hugging):**
   Every MacroscopicWindowPeer c unconditionally splits into:
   - StrictInteriorMacroscopicWindowPeer c (strict interior margin dist c (central (U k)) <= (4/(1+eps)) * r k infinitely often), or
   - BoundaryHuggingMacroscopicWindowPeer c (for every witnessing (U, r), dist c (central (U k)) / (4 * r k) -> 1 along active indices, forcing score c (U k) -> infinity whenever r k * jac (U k) -> infinity).

2. **Original Theorem 2 (strictInteriorMacroscopicWindowPeer_target_productCopy_and_infDyn_lock):**
   On every InfiniteReturns c with not Ample c and StrictInteriorMacroscopicWindowPeer c, the
   strict-interior scales carry simultaneous LocalCubic.Target.Initial or Repeat, Surgery.ProductCopy
   Short pairs (for bounded ||dyn c (period (U k))||), and the Half A / Half B InfDyn dichotomy
   (uniform positive floor on ||dyn c m||, or eventual failure of Visits.Low c C (period (U k))).

3. **Original Theorem 3 (multiscale_shell_cauchy_schwarz_length_blowup):**
   On every MultiScaleShellCrowd c, Cauchy-Schwarz forces
   1 <= 16 * C_0 ^ 2 * (m n : R) * sum_i (score c (V n i.castSucc))^-1
   and hence 1 / (16 * C_0 ^ 2 * sum_i (score c (V n i.castSucc))^-1) <= (m n : R) for every n.

4. **Original Theorem 4 (not_ample_finset_score_counting_barrier):**
   On every c with not Ample c, for every K > 0, there exist infinitely many N such that every
   Finset s of components with s.card = N contains a component U with K * N < score c U.

5. **Original Theorem 5 (volume_infiniteReturns_eq_zero_iff_fivefold_strict_interior_shell_cells):**
   Upgrades Pass 135's exact 5-cell equivalence by attaching the strict-interior vs boundary-hugging
   dichotomy to Cell 1 and not Ample c to Cell 3.
-/

namespace MandelbrotArea.QuadTransferKoebeStrictInteriorShellBridge

noncomputable section

open scoped Topology Real ENNReal
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Surgery
open MandelbrotArea.Periods.Surgery.ProductCopy
open MandelbrotArea.Periods.Surgery.ResidualProduct
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.QuadTransferDropTwinMinimalDescentBridge
open MandelbrotArea.QuadTransferFixedScaleMicroscopicSatelliteBridge
open MandelbrotArea.QuadTransferMicroscopicCascadeRigidityBridge
open MandelbrotArea.QuadTransferMandatoryShellEscapeBridge
open MandelbrotArea.QuadTransferDyadicKoebeChainBridge
open MandelbrotArea.QuadTransferKoebeDensityNullBridge
open MandelbrotArea.QuadTransferKoebeMultiScalePerturbBridge
open MandelbrotArea.QuadTransferKoebeWindowShellSplitBridge
open MandelbrotArea.QuadTransferKoebeCauchyHarnackPeerBridge
open MandelbrotArea.QuadTransferKoebeGainMarginBridge

/-- Strict-interior macroscopic-window regime: c lies strictly inside ball (central (U k)) (4 * r k)
with a uniform multiplicative margin 1 + eps infinitely often. -/
@[expose] public def StrictInteriorMacroscopicWindowPeer (c : ℂ) : Prop :=
  ∃ (ε : ℝ), 0 < ε ∧
    ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
      (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      ∃ᶠ k in atTop, 0 < r k ∧ dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k

/-- Boundary-hugging macroscopic-window regime: MacroscopicWindowPeer c holds, and for every
witnessing (U, r), active indices must satisfy dist c (central (U k)).val / (4 * r k) -> 1. -/
@[expose] public def BoundaryHuggingMacroscopicWindowPeer (c : ℂ) : Prop :=
  MacroscopicWindowPeer c ∧
    ∀ (U : ℕ → ↑components) (r : ℕ → ℝ),
      (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) →
      Tendsto r atTop (𝓝 0) →
      Tendsto (fun k => period (U k)) atTop atTop →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val < 4 * r k →
          (4 / (1 + ε)) * r k < dist c (central (U k)).val

/-- Original Theorem 1 (Cell 1 — Strict-Interior vs Boundary-Hugging Macroscopic-Window Dichotomy). -/
public theorem macroscopicWindowPeer_strict_interior_or_boundary_hugging
    {c : ℂ} (hmac : MacroscopicWindowPeer c) :
    (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
    (BoundaryHuggingMacroscopicWindowPeer c →
      ∀ (U : ℕ → ↑components) (r : ℕ → ℝ),
        (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) →
        Tendsto r atTop (𝓝 0) →
        Tendsto (fun k => period (U k)) atTop atTop →
        (∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
          0 < r k → dist c (central (U k)).val < 4 * r k →
            1 - η < dist c (central (U k)).val / (4 * r k)) ∧
        (Tendsto (fun k => r k * jac (U k)) atTop atTop →
          ∀ S : ℝ, ∀ᶠ k in atTop,
            0 < r k → dist c (central (U k)).val < 4 * r k → S < score c (U k))) := by
  constructor
  · by_cases hsi : StrictInteriorMacroscopicWindowPeer c
    · exact Or.inl hsi
    · refine Or.inr ⟨hmac, fun U r hwin hr0 hper ε hε => ?_⟩
      have hnot : ¬ (∃ᶠ k in atTop, 0 < r k ∧ dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k) :=
        fun hfreq => hsi ⟨ε, hε, U, r, hwin, hr0, hper, hfreq⟩
      rw [Filter.not_frequently] at hnot
      filter_upwards [hnot] with k hk hrpos _hdist
      push Not at hk
      exact hk hrpos
  · intro hbh U r hwin hr0 hper
    constructor
    · intro η hη
      set η' : ℝ := min (η / 2) (1 / 2)
      have hη'_pos : 0 < η' := lt_min (by linarith) (by norm_num)
      have hη'_le : η' ≤ 1 / 2 := min_le_right _ _
      have hη'_lt : η' < η := (min_le_left _ _).trans_lt (by linarith)
      have h1m : 0 < 1 - η' := by linarith
      set ε : ℝ := η' / (1 - η')
      have hε : 0 < ε := div_pos hη'_pos h1m
      have h1ε : 1 + ε = 1 / (1 - η') := by
        dsimp only [ε]
        field_simp [h1m.ne']
        ring
      filter_upwards [hbh.2 U r hwin hr0 hper ε hε] with k hk hrpos hdist
      have hlt := hk hrpos hdist
      have hgt : 1 - η' < dist c (central (U k)).val / (4 * r k) := by
        rw [lt_div_iff₀ (by positivity : 0 < 4 * r k)]
        have heq : (1 - η') * (4 * r k) = (4 / (1 + ε)) * r k := by
          rw [h1ε]
          field_simp [h1m.ne']
        linarith
      linarith
    · intro hrjac S
      have hbig : ∀ᶠ k in atTop, max 0 S < (2 * (r k * jac (U k))) ^ 2 := by
        have h2 : Tendsto (fun k => 2 * (r k * jac (U k))) atTop atTop :=
          Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hrjac
        filter_upwards [h2.eventually (eventually_gt_atTop (Real.sqrt (max 0 S) + 1))] with k hk
        have hsq_nn : 0 ≤ Real.sqrt (max 0 S) := Real.sqrt_nonneg _
        have hsq_lt : Real.sqrt (max 0 S) < 2 * (r k * jac (U k)) := by linarith
        have hlt2 := sq_lt_sq' (by linarith) hsq_lt
        rwa [Real.sq_sqrt (le_max_left _ _)] at hlt2
      filter_upwards [hbh.2 U r hwin hr0 hper 1 one_pos, hbig] with k hk hbg hrpos hdist
      have hlb : 2 * r k < dist c (central (U k)).val := by
        have h := hk hrpos hdist
        linarith
      have hjac_pos : 0 < jac (U k) := jac_pos (U k)
      have hmul : 2 * (r k * jac (U k)) < dist c (central (U k)).val * jac (U k) := by nlinarith
      have hsq : (2 * (r k * jac (U k))) ^ 2 < (dist c (central (U k)).val * jac (U k)) ^ 2 :=
        sq_lt_sq' (by nlinarith [mul_pos hrpos hjac_pos]) hmul
      change S < (dist c (central (U k)).val * jac (U k)) ^ 2
      have hmax : S ≤ max 0 S := le_max_right _ _
      linarith

private lemma strict_interior_gain_eventually
    {c : ℂ} {U : ℕ → ↑components} {r : ℕ → ℝ} {ε : ℝ}
    (hna : c ∉ attracting) (hε : 0 < ε)
    (hwin : ∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k))
    (hper : Tendsto (fun k => period (U k)) atTop atTop) :
    ∀ᶠ k in atTop,
      0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
      2 ≤ period (U k) ∧ ε ≤ Contacts.gain c (period (U k) - 1) := by
  filter_upwards [hwin, hper.eventually (eventually_ge_atTop 2)] with k hwk hp2 hrpos hmarg
  have h1ε : 0 < 1 + ε := by linarith
  have hdist : dist c (central (U k)).val < 4 * r k := by
    have hlt : 4 / (1 + ε) < 4 := by
      rw [div_lt_iff₀ h1ε]
      linarith
    nlinarith
  have hcl : Schottky.clear c (4 * r k) (period (U k) - 1) := by
    intro t ht i hi
    have ht_in : t ∈ ball (central (U k)).val (8 * r k) := by
      rw [Metric.mem_ball] at ht ⊢
      have htri := dist_triangle t c (central (U k)).val
      linarith
    exact hwk.free t ht_in i hi
  set n : ℕ := period (U k) - 1
  have hprox_prev : 4 * r k ≤ Contacts.proximity c (n - 1) := by
    by_contra hlt
    push Not at hlt
    have hspec := (Contacts.closest_spec c (n - 1)).1
    have hG_per : period (Contacts.closest c (n - 1)) ≤ n := by omega
    have hG_in : (central (Contacts.closest c (n - 1))).val ∈ ball c (4 * r k) := by
      rw [Metric.mem_ball, dist_comm]
      exact hlt
    have hG_pos : 0 < period (Contacts.closest c (n - 1)) := period_pos _
    exact hcl (central (Contacts.closest c (n - 1))).val hG_in
      (period (Contacts.closest c (n - 1)) - 1) (by omega) (central_hit _).hit
  have hprox_cur : Contacts.proximity c n ≤ dist c (central (U k)).val :=
    (Contacts.closest_spec c n).2 (U k) (by omega)
  have hprox_pos : 0 < Contacts.proximity c n := Contacts.proximity_pos hna n
  have hdist_pos : 0 < dist c (central (U k)).val := center_dist_pos hna (U k)
  have hgain_lb : 4 * r k / dist c (central (U k)).val - 1 ≤ Contacts.gain c n := by
    rw [Contacts.gain]
    have hdiv1 : 4 * r k / dist c (central (U k)).val ≤ 4 * r k / Contacts.proximity c n :=
      div_le_div_of_nonneg_left (by positivity) hprox_pos hprox_cur
    have hdiv2 : 4 * r k / Contacts.proximity c n ≤ Contacts.proximity c (n - 1) / Contacts.proximity c n :=
      div_le_div_of_nonneg_right hprox_prev hprox_pos.le
    linarith
  have hratio : 1 + ε ≤ 4 * r k / dist c (central (U k)).val := by
    rw [le_div_iff₀ hdist_pos]
    have hmul := mul_le_mul_of_nonneg_left hmarg h1ε.le
    have hrew : (1 + ε) * (4 / (1 + ε) * r k) = 4 * r k := by field_simp [h1ε.ne']
    linarith
  exact ⟨hp2, by linarith⟩

/-- Original Theorem 2 (Cell 1 — Strict-Interior Macroscopic-Window Target / ProductCopy / InfDyn
Lock). -/
public theorem strictInteriorMacroscopicWindowPeer_target_productCopy_and_infDyn_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hnotA : ¬Ample c)
    (hsi : StrictInteriorMacroscopicWindowPeer c) :
    ∃ (ε : ℝ) (U : ℕ → ↑components) (r : ℕ → ℝ),
      0 < ε ∧
      (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      (∃ᶠ k in atTop, 0 < r k ∧ dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k) ∧
      (∀ (A η : ℝ) (q : ℕ), 0 < A → 0 < q → 0 < η → η ≤ 1 →
        ∀ᶠ k in atTop,
          0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
          ‖dyn c (period (U k))‖ ≤ A →
          LocalCubic.Target.Initial c (period (U k) - 1) q η ∨
            LocalCubic.Target.Repeat c (period (U k) - 1) q η) ∧
      (∀ (B A D T H : ℝ) (q : ℕ),
        Visits.Rescaling.Span.scaleCost ≤ A → 2 ≤ H → 1 ≤ T → 1 ≤ B → 0 < D → 0 < q →
        ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ k in atTop,
          0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
          ‖dyn c (period (U k))‖ ≤ D →
          ∃ i j : ℕ, 2 * (i + j) + 1 < period (U k) - 1 ∧
            Short c (period (U k) - 1) i j A H C ∧
            (q * (j + 1) ≤ period (U k) ∨
              (i < j ∧ (∀ l ≤ i, T * ‖critical j c‖ < ‖critical l c‖) ∧
                Replica c i j B ∧
                Small c (period (U k) - 1) i j A))) ∧
      ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
          ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, Visits.Low c C n → η / (2 * C) ≤ ‖critical n c‖) ∨
       (∀ C : ℝ, 1 ≤ C → ∀ᶠ k in atTop,
          0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
          ¬Visits.Low c C (period (U k)))) := by
  obtain ⟨ε, hε, U, r, hwin, hr0, hper, hfreq⟩ := hsi
  have hexc : c ∈ exceptional := hinf.exceptional_mem
  have hper_sub : Tendsto (fun k => period (U k) - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => by
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hper (b + 1)
      exact ⟨N, fun k hk => by have := hN k hk; omega⟩
  have hgain_ev := strict_interior_gain_eventually hexc.2 hε hwin hper
  refine ⟨ε, U, r, hε, hwin, hr0, hper, hfreq, ?_, ?_, ?_⟩
  · intro A η q hA hq hη0 hη1
    have hEv := local_cubic_target_initial_or_repeat_of_not_ample hexc hnotA hε hA hq hη0 hη1
    filter_upwards [hgain_ev, hper_sub.eventually hEv] with k hgk hEk hrpos hmarg hdyn
    obtain ⟨hp2, hgain⟩ := hgk hrpos hmarg
    have hsucc : period (U k) - 1 + 1 = period (U k) := by omega
    rw [hsucc] at hEk
    exact hEk hdyn hgain
  · intro B A D T H q hA hH hT hB hD hq
    obtain ⟨C, hC, hall⟩ := ProductCopy.alternative hε hA hH hT hB hD q hq
    refine ⟨C, hC, ?_⟩
    filter_upwards [hgain_ev, hper_sub.eventually (hall hexc hnotA)] with k hgk hEk hrpos hmarg hdyn
    obtain ⟨hp2, hgain⟩ := hgk hrpos hmarg
    have hsucc : period (U k) - 1 + 1 = period (U k) := by omega
    rw [hsucc] at hEk
    exact hEk hdyn hgain
  · by_cases hinf0 : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η
    · refine Or.inr fun C hC => ?_
      exact (macroscopicWindowPeer_strict_interior_low_clash hexc hnotA hC hε hwin hper).2 hinf0
    · left
      push Not at hinf0
      obtain ⟨η, hη, hlb⟩ := hinf0
      refine ⟨η, hη, hlb, fun C hC n hLow => ?_⟩
      have hCpos : 0 < C := zero_lt_one.trans_le hC
      have h0 : ‖dyn c n‖ ≤ C := by
        have h := hLow 0 (Nat.zero_le n)
        have hd0 : dyn c 0 = 1 := by simp [dyn, orbit]
        simpa [hd0] using h
      have hsucc : ‖dyn c (n + 1)‖ = 2 * ‖critical n c‖ * ‖dyn c n‖ := by
        rw [dyn_succ, norm_mul, norm_mul, Complex.norm_two]
      have h1 : η ≤ 2 * ‖critical n c‖ * C := by
        have hle := hlb (n + 1)
        rw [hsucc] at hle
        have hnn : 0 ≤ 2 * ‖critical n c‖ := by positivity
        exact hle.trans (mul_le_mul_of_nonneg_left h0 hnn)
      rw [div_le_iff₀ (by positivity : 0 < 2 * C)]
      linarith

/-- Original Theorem 3 (Cell 3 — Quantitative Cauchy-Schwarz Chain-Length Blowup on
MultiScaleShellCrowd). -/
public theorem multiscale_shell_cauchy_schwarz_length_blowup
    {c : ℂ} (hmsc : MultiScaleShellCrowd c) :
    ∃ (C₀ r₀ : ℝ), 1 ≤ C₀ ∧ 0 < r₀ ∧
      ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components),
        Tendsto (fun n => ∑ i : Fin (m n), (score c (V n i.castSucc))⁻¹) atTop (𝓝 0) ∧
        (∀ n : ℕ, 1 ≤ 16 * C₀ ^ 2 * (m n : ℝ) * ∑ i : Fin (m n), (score c (V n i.castSucc))⁻¹) ∧
        (∀ n : ℕ, 0 < ∑ i : Fin (m n), (score c (V n i.castSucc))⁻¹ ∧
          1 / (16 * C₀ ^ 2 * ∑ i : Fin (m n), (score c (V n i.castSucc))⁻¹) ≤ (m n : ℝ)) := by
  obtain ⟨C₀, r₀, hC₀, hr₀, m, V, _hm1, _hsub, hsqrt_lb, hharm0, _hm_top⟩ := hmsc
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hcs : ∀ n : ℕ,
      1 ≤ 16 * C₀ ^ 2 * (m n : ℝ) * ∑ i : Fin (m n), (score c (V n i.castSucc))⁻¹ := by
    intro n
    have hlb : 1 / (4 * C₀) ≤ ∑ i : Fin (m n), (Real.sqrt (score c (V n i.castSucc)))⁻¹ := hsqrt_lb n
    have hsq_lb : (1 / (4 * C₀)) ^ 2 ≤ (∑ i : Fin (m n), (Real.sqrt (score c (V n i.castSucc)))⁻¹) ^ 2 :=
      sq_le_sq' (by linarith [show (0 : ℝ) < 1 / (4 * C₀) by positivity]) hlb
    have hCS : (∑ i : Fin (m n), (Real.sqrt (score c (V n i.castSucc)))⁻¹) ^ 2 ≤
        (m n : ℝ) * ∑ i : Fin (m n), ((Real.sqrt (score c (V n i.castSucc)))⁻¹) ^ 2 := by
      set f : Fin (m n) → ℝ := fun i => (Real.sqrt (score c (V n i.castSucc)))⁻¹
      have hnn : 0 ≤ ∑ i : Fin (m n), ∑ j : Fin (m n), (f i - f j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ i : Fin (m n), ∑ j : Fin (m n), (f i - f j) ^ 2 =
          2 * ((m n : ℝ) * ∑ i : Fin (m n), (f i) ^ 2 - (∑ i : Fin (m n), f i) ^ 2) := by
        have h1 : ∀ i : Fin (m n), ∑ j : Fin (m n), (f i - f j) ^ 2 =
            (m n : ℝ) * (f i) ^ 2 - 2 * (f i * (∑ j : Fin (m n), f j)) + ∑ j : Fin (m n), (f j) ^ 2 := by
          intro i
          simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      linarith
    have hsum_eq : ∑ i : Fin (m n), ((Real.sqrt (score c (V n i.castSucc)))⁻¹) ^ 2 =
        ∑ i : Fin (m n), (score c (V n i.castSucc))⁻¹ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inv_pow, Real.sq_sqrt (show 0 ≤ score c (V n i.castSucc) from sq_nonneg _)]
    rw [hsum_eq] at hCS
    have hcomb : (1 / (4 * C₀)) ^ 2 ≤ (m n : ℝ) * ∑ i : Fin (m n), (score c (V n i.castSucc))⁻¹ :=
      hsq_lb.trans hCS
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 16 * C₀ ^ 2)
    have hlhs : 16 * C₀ ^ 2 * (1 / (4 * C₀)) ^ 2 = 1 := by field_simp [hC₀_pos.ne']; ring
    linarith
  have hdiv : ∀ n : ℕ,
      0 < ∑ i : Fin (m n), (score c (V n i.castSucc))⁻¹ ∧
      1 / (16 * C₀ ^ 2 * ∑ i : Fin (m n), (score c (V n i.castSucc))⁻¹) ≤ (m n : ℝ) := by
    intro n
    have h1 := hcs n
    have hnn : 0 ≤ ∑ i : Fin (m n), (score c (V n i.castSucc))⁻¹ :=
      Finset.sum_nonneg fun i _ => inv_nonneg.mpr (sq_nonneg _)
    have hpos : 0 < ∑ i : Fin (m n), (score c (V n i.castSucc))⁻¹ := by
      by_contra hle
      push Not at hle
      have h0 : ∑ i : Fin (m n), (score c (V n i.castSucc))⁻¹ = 0 := le_antisymm hle hnn
      rw [h0, mul_zero] at h1
      linarith
    refine ⟨hpos, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact ⟨C₀, r₀, hC₀, hr₀, m, V, hharm0, hcs, hdiv⟩

/-- Original Theorem 4 (Cell 3 — Direct not Ample Score-Counting Barrier on Finite Component
Collections). -/
public theorem not_ample_finset_score_counting_barrier
    {c : ℂ} (hnotA : ¬Ample c) {K : ℝ} (hK : 0 < K) :
    ∃ᶠ N : ℕ in atTop, ∀ s : Finset ↑components, s.card = N → ∃ U ∈ s, K * (N : ℝ) < score c U := by
  by_contra hno
  rw [Filter.not_frequently] at hno
  apply hnotA
  refine ⟨16 * K, by positivity, ?_⟩
  filter_upwards [hno] with N hN
  push Not at hN
  obtain ⟨s, hcard, hle⟩ := hN
  refine ⟨s, hcard, fun U hU => ?_⟩
  have hsc : (dist c (central U).val * jac U) ^ 2 ≤ K * (N : ℝ) := hle U hU
  have hjac_pos : 0 < jac U := jac_pos U
  have hball_sub : ball (central U).val (1 / (4 * jac U)) ⊆ U.val := (center_estimate U).1
  have hU_fin : volume U.val ≠ ⊤ := measure_ne_top_of_subset (component_sub U) Interior.finite_M
  have hvol_lb : (π / 16) * (jac U)⁻¹ ^ 2 ≤ volume.real U.val := by
    have hmono := measureReal_mono hball_sub hU_fin
    have hvolB : volume.real (ball (central U).val (1 / (4 * jac U))) = (π / 16) * (jac U)⁻¹ ^ 2 := by
      rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi]
      field_simp [hjac_pos.ne']
      ring
    linarith
  have hpi : 0 < π := Real.pi_pos
  have hmul : (dist c (central U).val) ^ 2 * π ≤ K * (N : ℝ) * (π * (jac U)⁻¹ ^ 2) := by
    have h1 : (dist c (central U).val) ^ 2 ≤ K * (N : ℝ) * (jac U)⁻¹ ^ 2 := by
      have hrew : (dist c (central U).val * jac U) ^ 2 * (jac U)⁻¹ ^ 2 = (dist c (central U).val) ^ 2 := by
        field_simp [hjac_pos.ne']
      have := mul_le_mul_of_nonneg_right hsc (sq_nonneg (jac U)⁻¹)
      linarith
    have := mul_le_mul_of_nonneg_right h1 hpi.le
    linarith
  have hKN_nn : 0 ≤ 16 * K * (N : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hvol_lb hKN_nn
  have hrew2 : 16 * K * (N : ℝ) * ((π / 16) * (jac U)⁻¹ ^ 2) = K * (N : ℝ) * (π * (jac U)⁻¹ ^ 2) := by
    ring
  linarith

/-- Original Theorem 5 (Upgraded 5-Cell Equivalence for volume {c | InfiniteReturns c} = 0):
Equips Cell 1 with the strict-interior vs boundary-hugging dichotomy and Cell 3 with not Ample c. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_strict_interior_shell_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroFreeCauchyMacroWindow c ∧
        MacroscopicGainMarginLock c ∧ ¬Ample c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c ∧ ¬Ample c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_gain_margin_cells]
  have hcell1 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧ ThickAt exceptional c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroFreeCauchyMacroWindow c ∧
        MacroscopicGainMarginLock c ∧ ¬Ample c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrb, hpeer, hmac, hth, hzf, hgm, hna⟩
      exact ⟨hinf, hrb, hpeer, hmac,
        (macroscopicWindowPeer_strict_interior_or_boundary_hugging hmac).1, hth, hzf, hgm, hna⟩
    · rintro ⟨hinf, hrb, hpeer, hmac, _, hth, hzf, hgm, hna⟩
      exact ⟨hinf, hrb, hpeer, hmac, hth, hzf, hgm, hna⟩
  have hcell3_iff :
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c} = 0 := by
    constructor
    · intro h0
      refine measure_mono_null (fun c hc => ?_) h0
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1⟩
    · intro h0
      have hsub :
          {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
            UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
            VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
            ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c} ⊆
          {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
            UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
            VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
            ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c} ∪
          {c : ℂ | c ∈ M ∧ Ample c} := by
        rintro c ⟨hinf, hrb, humc, hmse, hvl2, hmsc, hnh, hna⟩
        by_cases hamp : Ample c
        · right; exact ⟨hinf.exceptional_mem.1, hamp⟩
        · left; exact ⟨hinf, hrb, humc, hmse, hvl2, hmsc, hnh, hna, hamp⟩
      exact measure_mono_null hsub (measure_union_null h0 ample_null)
  rw [hcell1, hcell3_iff]

end

end MandelbrotArea.QuadTransferKoebeStrictInteriorShellBridge
