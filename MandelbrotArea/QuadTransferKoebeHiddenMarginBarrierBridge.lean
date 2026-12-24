module

public import MandelbrotArea.QuadTransferKoebeHiddenShellPrefixBridge
public import MandelbrotArea.QuadTransferInfDynDichotomyBridge
public import MandelbrotArea.SurgeryMarginFloor
public import MandelbrotArea.SurgeryThresholdDisk
public import MandelbrotArea.CubicLocation
public import MandelbrotArea.SurgeryBarrierRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Pass 138: Unconditional Polynomial Dynamical-Derivative Floor, No-DeepPoint / CubicLocation Lock, Barrier Escape & Harnack-Cocycle Dichotomy on `Periods.hidden`, and Sharp Polynomial Floor on Cell 1

Building directly on Pass 137 (`QuadTransferKoebeHiddenShellPrefixBridge.lean`):

1. **Original Theorem 1 (`hidden_unconditional_schottky_margin_and_no_deepPoint_lock`):**
   Pointwise on EVERY `c ∈ Periods.hidden` (Cells 4 & 5, zero measure-theory loss, no `ThickAt`):
   - `Schottky.clear c R₀ n` holds for EVERY `n : ℕ` (where `R₀ = Metric.infDist c Mᶜ > 0`).
   - Sending `n → ∞` and `A → 0⁺` in `Surgery.Margin.lower` yields the sharp constant-1
     polynomial dynamical-derivative floor `1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn x i‖` for EVERY
     `x ∈ ball c R₀` and EVERY `i : ℕ`.
   - `Surgery.Threshold.Located.separation` at `y = x` yields `¬Surgery.Threshold.Located x i`
     and `¬Visits.DeepPoint x i` for EVERY `x ∈ ball c R₀` and EVERY `i : ℕ`.
   - `Visits.no_deep` and `Visits.no_either` therefore hold on `ball c R₀` for ALL `n : ℕ`:
     `R₀ * ‖deriv (fun z => dyn z n) c‖ ≤ 2 * Visits.logPrice c n * ‖dyn c n‖` and
     `R₀ * ‖deriv (critical n) c‖ ≤ 2 * (Visits.logPrice c n + Visits.logPrice c (n + 1)) * ‖critical n c‖`.

2. **Original Theorem 2 (`hidden_proximity_gain_and_barrier_escape_lock`):**
   Pointwise on EVERY `c ∈ Periods.hidden`:
   - `R₀ ≤ Contacts.proximity c n` for every `n : ℕ`.
   - `Contacts.proximity c` converges to some `L ≥ R₀ > 0`, forcing `Tendsto (Contacts.gain c) atTop (𝓝 0)`.
   - **Barrier Escape Lock:** whenever `0 < n` and `‖dyn c n‖ < B`, `(Surgery.Barrier.roots c n B).Nonempty`,
     every `V ∈ Surgery.Barrier.roots c n B` satisfies `R₀ ≤ dist c (central V).val`, and
     `¬(Sublevel.piece c n B ⊆ ball c R₀)`.

3. **Original Theorem 3 (`hidden_infiniteReturns_inf_dyn_harnack_barrier_dichotomy`):**
   Pointwise on EVERY `c ∈ Periods.hidden` with `Renorm.InfiniteReturns c` (Cells 4 & 5):
   - Along any deep-return subsequence `critical (n k) c → 0`, the dynamical-derivative cocycle
     converges: `∀ j : ℕ, Tendsto (fun k => dyn c (n k + 1 + j) / dyn c (n k + 1)) atTop (𝓝 (dyn c j))`.
   - Combines pointwise `¬Ample c` with `QuadTransferInfDynDichotomyBridge` and
     `QuadTransferHiddenMultiplicativeHarnackBridge`:
     * **Half A** (`∃ η > 0, ∀ m, η ≤ ‖dyn c m‖`): `Low c C n → η / (2 * C) ≤ ‖critical n c‖`,
       and along any `critical (n k) c → 0`, `‖dyn c (n k)‖ → ∞` while the signed prefix sum
       collapses: `∑ j ∈ Finset.range (n k + 1), (dyn c j)⁻¹ → 0`.
     * **Half B** (`∀ η > 0, ∃ m, ‖dyn c m‖ < η`): along `Low c C (n + 1)`, `‖dyn c (n + 1)‖`
       is sandwiched between `((n + 1 : ℝ) + 1) ^ (-3)` and `ε`, while `Surgery.Barrier.total c (n + 1) B → ∞`
       with nonempty `roots c (n + 1) B` lying entirely outside `ball c R₀` and `Sublevel.piece c (n + 1) B`
       escaping `ball c R₀`.

4. **Original Theorem 4 (`macroscopicWindowPeer_unconditional_polynomial_dyn_floor_and_no_deepPoint`):**
   Pointwise on EVERY `c ∉ attracting` with `MacroscopicWindowPeer c` (ALL of Cell 1 — both
   `StrictInterior` and `BoundaryHugging`, with NO `ThickAt` required):
   - Sending `k → ∞` in `MacroscopicGainMarginLock`'s `Surgery.Margin.lower` at `x = c` yields
     `∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖`.
   - `Surgery.Threshold.Located.separation` on the Schottky-clear macroscopic windows yields
     `∀ i : ℕ, ¬Surgery.Threshold.Located c i ∧ ¬Visits.DeepPoint c i`.

5. **Original Theorem 5 (`volume_infiniteReturns_eq_zero_iff_fivefold_hidden_margin_barrier_cells`):**
   Upgrades Pass 137's exact 5-cell equivalence for `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
   by equipping Cell 1 with `(∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i)`
   and Cells 4 & 5 with `Tendsto (Contacts.gain c) atTop (𝓝 0)` and
   `(∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i)`.
-/

namespace MandelbrotArea.QuadTransferKoebeHiddenMarginBarrierBridge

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
open MandelbrotArea.QuadTransferKoebeStrictInteriorShellBridge
open MandelbrotArea.QuadTransferKoebeHiddenShellPrefixBridge

private lemma hidden_not_attracting {c : ℂ} (hh : c ∈ Periods.hidden) : c ∉ attracting :=
  fun hA => hh.2 (subset_closure hA)

private lemma hidden_schottky_clear_all {c : ℂ} (hh : c ∈ Periods.hidden) (n : ℕ) :
    Schottky.clear c (Metric.infDist c Mᶜ) n := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  intro t ht i _hi
  exact (hmax.2.2.1 t ht i).1

/-- Original Theorem 1 (Cells 4 & 5 — Unconditional Schottky Clearance, Sharp Constant-1
Polynomial Dynamical-Derivative Floor, No-Located / No-DeepPoint, and CubicLocation Bounds on
`Periods.hidden`). -/
public theorem hidden_unconditional_schottky_margin_and_no_deepPoint_lock
    {c : ℂ} (hh : c ∈ Periods.hidden) :
    (∀ n : ℕ, Schottky.clear c (Metric.infDist c Mᶜ) n) ∧
    (∀ x ∈ ball c (Metric.infDist c Mᶜ), ∀ i : ℕ,
      1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn x i‖) ∧
    (∀ x ∈ ball c (Metric.infDist c Mᶜ), ∀ i : ℕ,
      ¬Surgery.Threshold.Located x i ∧ ¬Visits.DeepPoint x i) ∧
    (∀ n : ℕ,
      Metric.infDist c Mᶜ * ‖deriv (fun z => dyn z n) c‖ ≤
        2 * Visits.logPrice c n * ‖dyn c n‖) ∧
    (∀ n : ℕ,
      Metric.infDist c Mᶜ * ‖deriv (critical n) c‖ ≤
        2 * (Visits.logPrice c n + Visits.logPrice c (n + 1)) * ‖critical n c‖) := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  have hball_sub : ball c (Metric.infDist c Mᶜ) ⊆ Periods.hidden := hmax.2.1
  have hcna : c ∉ attracting := hidden_not_attracting hh
  have hcl : ∀ n : ℕ, Schottky.clear c (Metric.infDist c Mᶜ) n :=
    hidden_schottky_clear_all hh
  have hpoly : ∀ x ∈ ball c (Metric.infDist c Mᶜ), ∀ i : ℕ,
      1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn x i‖ := by
    intro x hx i
    have hdist : dist c x < Metric.infDist c Mᶜ := by
      rwa [Metric.mem_ball, dist_comm] at hx
    have hgap : 0 < Metric.infDist c Mᶜ - dist c x := sub_pos.mpr hdist
    have hle_exp : ∀ A : ℝ, 0 < A →
        1 ≤ Real.exp A * (((i : ℝ) + 1) ^ 3 * ‖dyn x i‖) := by
      intro A hA
      obtain ⟨N, hN⟩ := exists_nat_gt (10 ^ 24 * Metric.infDist c Mᶜ * (i : ℝ) /
        (A * (Metric.infDist c Mᶜ - dist c x)))
      let n : ℕ := max i N
      have hin : i ≤ n := le_max_left i N
      have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right i N
      have hdenom : 0 < A * (Metric.infDist c Mᶜ - dist c x) := mul_pos hA hgap
      have hr : 10 ^ 24 * Metric.infDist c Mᶜ * (i : ℝ) ≤
          A * (n : ℝ) * (Metric.infDist c Mᶜ - dist c x) := by
        have h1 : 10 ^ 24 * Metric.infDist c Mᶜ * (i : ℝ) <
            (N : ℝ) * (A * (Metric.infDist c Mᶜ - dist c x)) :=
          (div_lt_iff₀ hdenom).mp hN
        have h2 : (N : ℝ) * (A * (Metric.infDist c Mᶜ - dist c x)) ≤
            (n : ℝ) * (A * (Metric.infDist c Mᶜ - dist c x)) :=
          mul_le_mul_of_nonneg_right hNn hdenom.le
        linarith
      exact Surgery.Margin.lower hcna (hcl n) hdist hin hA.le hr
    by_contra hlt
    push Not at hlt
    set v : ℝ := ((i : ℝ) + 1) ^ 3 * ‖dyn x i‖
    have hv_nonneg : 0 ≤ v := by positivity
    by_cases hv0 : v = 0
    · have h1 := hle_exp 1 one_pos
      rw [hv0, mul_zero] at h1
      linarith
    · have hv_pos : 0 < v := lt_of_le_of_ne hv_nonneg (Ne.symm hv0)
      have hinv : 1 < 1 / v := (one_lt_div hv_pos).mpr hlt
      set A : ℝ := Real.log (1 / v) / 2
      have hA_pos : 0 < A := by
        dsimp only [A]
        exact div_pos (Real.log_pos hinv) two_pos
      have h1 := hle_exp A hA_pos
      have hexp_lt : Real.exp A < 1 / v := by
        have hlog_lt : A < Real.log (1 / v) := by
          dsimp only [A]
          linarith [Real.log_pos hinv]
        calc Real.exp A < Real.exp (Real.log (1 / v)) := Real.exp_lt_exp.mpr hlog_lt
          _ = 1 / v := Real.exp_log (by positivity)
      have hprod_lt : Real.exp A * v < 1 := by
        calc Real.exp A * v < (1 / v) * v := mul_lt_mul_of_pos_right hexp_lt hv_pos
          _ = 1 := one_div_mul_cancel hv_pos.ne'
      linarith
  have hnoloc : ∀ x ∈ ball c (Metric.infDist c Mᶜ), ∀ i : ℕ,
      ¬Surgery.Threshold.Located x i ∧ ¬Visits.DeepPoint x i := by
    intro x hx i
    have hdist : dist c x < Metric.infDist c Mᶜ := by
      rwa [Metric.mem_ball, dist_comm] at hx
    have hxna : x ∉ attracting := hidden_not_attracting (hball_sub hx)
    have hnl : ∀ m : ℕ, ¬Surgery.Threshold.Located x m := by
      intro m hloc
      have hsep := hloc.separation le_rfl (hcl m) hxna
      simp only [dist_self, mul_zero, add_zero] at hsep
      linarith
    exact ⟨hnl i, fun hdp => hnl (914 * i) (Surgery.Threshold.deep hdp)⟩
  have hnodeep : ∀ n : ℕ,
      Metric.infDist c Mᶜ * ‖deriv (fun z => dyn z n) c‖ ≤
        2 * Visits.logPrice c n * ‖dyn c n‖ :=
    fun n => Visits.no_deep hcna hR₀ (fun x hx => (hnoloc x hx n).2)
  have hnoeither : ∀ n : ℕ,
      Metric.infDist c Mᶜ * ‖deriv (critical n) c‖ ≤
        2 * (Visits.logPrice c n + Visits.logPrice c (n + 1)) * ‖critical n c‖ :=
    fun n => Visits.no_either hcna hR₀
      (fun x hx => (hnoloc x hx n).2)
      (fun x hx => (hnoloc x hx (n + 1)).2)
  exact ⟨hcl, hpoly, hnoloc, hnodeep, hnoeither⟩

/-- Original Theorem 2 (Cells 4 & 5 — Proximity Floor, Vanishing `Contacts.gain`, and
`Surgery.Barrier` Escape Outside `ball c (Metric.infDist c Mᶜ)` on `Periods.hidden`). -/
public theorem hidden_proximity_gain_and_barrier_escape_lock
    {c : ℂ} (hh : c ∈ Periods.hidden) :
    (∀ n : ℕ, Metric.infDist c Mᶜ ≤ Contacts.proximity c n) ∧
    (∃ L : ℝ, Metric.infDist c Mᶜ ≤ L ∧ Tendsto (Contacts.proximity c) atTop (𝓝 L)) ∧
    Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
    (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
      (Surgery.Barrier.roots c n B).Nonempty ∧
      (∀ V ∈ Surgery.Barrier.roots c n B, Metric.infDist c Mᶜ ≤ dist c (central V).val) ∧
      ¬(Sublevel.piece c n B ⊆ ball c (Metric.infDist c Mᶜ))) := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  have hcna : c ∉ attracting := hidden_not_attracting hh
  have hdist_ge : ∀ V : ↑components, Metric.infDist c Mᶜ ≤ dist c (central V).val :=
    hmax.2.2.2
  have hprox_ge : ∀ n : ℕ, Metric.infDist c Mᶜ ≤ Contacts.proximity c n :=
    fun n => hdist_ge (Contacts.closest c n)
  have hanti : Antitone (Contacts.proximity c) := fun _ _ h => Contacts.proximity_mono c h
  have hbdd : BddBelow (Set.range (Contacts.proximity c)) := by
    refine ⟨Metric.infDist c Mᶜ, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hprox_ge n
  have hlim : Tendsto (Contacts.proximity c) atTop (𝓝 (⨅ n, Contacts.proximity c n)) :=
    tendsto_atTop_ciInf hanti hbdd
  have hL_ge : Metric.infDist c Mᶜ ≤ ⨅ n, Contacts.proximity c n :=
    le_ciInf hprox_ge
  have hL_pos : 0 < ⨅ n, Contacts.proximity c n := lt_of_lt_of_le hR₀ hL_ge
  have hgain_zero : Tendsto (Contacts.gain c) atTop (𝓝 0) := by
    have hprev : Tendsto (fun n : ℕ => Contacts.proximity c (n - 1)) atTop
        (𝓝 (⨅ n, Contacts.proximity c n)) :=
      hlim.comp (tendsto_sub_atTop_nat 1)
    have hdiv : Tendsto (fun n : ℕ => Contacts.proximity c (n - 1) / Contacts.proximity c n)
        atTop (𝓝 ((⨅ n, Contacts.proximity c n) / (⨅ n, Contacts.proximity c n))) :=
      hprev.div hlim hL_pos.ne'
    rw [div_self hL_pos.ne'] at hdiv
    have hsub := hdiv.sub_const (1 : ℝ)
    rw [sub_self] at hsub
    exact hsub
  have hbar : ∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
      (Surgery.Barrier.roots c n B).Nonempty ∧
      (∀ V ∈ Surgery.Barrier.roots c n B, Metric.infDist c Mᶜ ≤ dist c (central V).val) ∧
      ¬(Sublevel.piece c n B ⊆ ball c (Metric.infDist c Mᶜ)) := by
    intro n B hn hltB
    have hrad := Surgery.Barrier.radial hcna hn hltB
    have hne : (Surgery.Barrier.roots c n B).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.prod_empty, one_mul] at hrad
      linarith
    have hroots_ge : ∀ V ∈ Surgery.Barrier.roots c n B,
        Metric.infDist c Mᶜ ≤ dist c (central V).val :=
      fun V _ => hdist_ge V
    have hescape : ¬(Sublevel.piece c n B ⊆ ball c (Metric.infDist c Mᶜ)) := by
      intro hsub
      obtain ⟨V, hV⟩ := hne
      have hVpiece : (central V).val ∈ Sublevel.piece c n B :=
        (Surgery.Barrier.mem_roots.mp hV).2
      have hVball : (central V).val ∈ ball c (Metric.infDist c Mᶜ) := hsub hVpiece
      rw [Metric.mem_ball, dist_comm] at hVball
      linarith [hdist_ge V]
    exact ⟨hne, hroots_ge, hescape⟩
  exact ⟨hprox_ge, ⟨⨅ n, Contacts.proximity c n, hL_ge, hlim⟩, hgain_zero, hbar⟩

/-- Original Theorem 3 (Cells 4 & 5 — Dynamical-Derivative Cocycle Limit and Pointwise
Half A / Half B Harnack-Barrier Dichotomy on `Periods.hidden ∩ InfiniteReturns`). -/
public theorem hidden_infiniteReturns_inf_dyn_harnack_barrier_dichotomy
    {c : ℂ} (hh : c ∈ Periods.hidden) (hinf : Renorm.InfiniteReturns c) :
    (∀ (n : ℕ → ℕ), Tendsto (fun k => critical (n k) c) atTop (𝓝 0) →
      ∀ j : ℕ, Tendsto (fun k => dyn c (n k + 1 + j) / dyn c (n k + 1)) atTop (𝓝 (dyn c j))) ∧
    ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
        (∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, Visits.Low c C n → η / (2 * C) ≤ ‖critical n c‖) ∧
        (∀ (n : ℕ → ℕ), Tendsto (fun k => critical (n k) c) atTop (𝓝 0) →
          Tendsto (fun k => ‖dyn c (n k)‖) atTop atTop ∧
          Tendsto (fun k => ∑ j ∈ Finset.range (n k + 1), (dyn c j)⁻¹) atTop (𝓝 0))) ∨
     ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
      ∀ C ε B K : ℝ, 1 ≤ C → 0 < ε → 0 < B →
        ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
          1 ≤ ((n + 1 : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ ∧
          ‖dyn c (n + 1)‖ < ε ∧
          K < Surgery.Barrier.total c (n + 1) B ∧
          (Surgery.Barrier.roots c (n + 1) B).Nonempty ∧
          (∀ V ∈ Surgery.Barrier.roots c (n + 1) B,
            Metric.infDist c Mᶜ ≤ dist c (central V).val) ∧
          ¬(Sublevel.piece c (n + 1) B ⊆ ball c (Metric.infDist c Mᶜ)))) := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  have hpt := hidden_pointwise_not_ample_and_zero_attracting_density hh
  have hnotA : ¬Ample c := hpt.1
  have hlock1 := hidden_unconditional_schottky_margin_and_no_deepPoint_lock hh
  have hlock2 := hidden_proximity_gain_and_barrier_escape_lock hh
  have hnz : ∀ m : ℕ, dyn c m ≠ 0 := hinf.nonzero
  -- Part 1: Dynamical-derivative renormalization cocycle limit along any deep return
  have hcocycle : ∀ (n : ℕ → ℕ), Tendsto (fun k => critical (n k) c) atTop (𝓝 0) →
      ∀ j : ℕ, Tendsto (fun k => dyn c (n k + 1 + j) / dyn c (n k + 1)) atTop (𝓝 (dyn c j)) := by
    intro n hcrit0 j
    have hsub := hidden_deep_return_uniform_subdisk_collapse hh hcrit0
      (show (0 : ℝ) < Metric.infDist c Mᶜ / 2 by linarith) (by linarith)
    have hcrit_j : ∀ i : ℕ, Tendsto (fun k => critical (n k + 1 + i) c) atTop (𝓝 (critical i c)) := by
      intro i
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := hsub.2.2.2 i ε hε
      refine ⟨K, fun k hk => ?_⟩
      simpa only [dist_eq_norm] using hK k hk c (Metric.mem_closedBall_self (by positivity))
    induction j with
    | zero =>
      simp only [add_zero]
      have hconst : (fun k => dyn c (n k + 1) / dyn c (n k + 1)) = fun _ => (1 : ℂ) := by
        ext k
        exact div_self (hnz (n k + 1))
      rw [hconst]
      exact tendsto_const_nhds
    | succ j ih =>
      have hstep : (fun k => dyn c (n k + 1 + (j + 1)) / dyn c (n k + 1)) =
          fun k => (2 * critical (n k + 1 + j) c) * (dyn c (n k + 1 + j) / dyn c (n k + 1)) := by
        ext k
        rw [show n k + 1 + (j + 1) = (n k + 1 + j) + 1 by omega, dyn_succ]
        ring
      rw [hstep, dyn_succ]
      exact ((hcrit_j j).const_mul (2 : ℂ)).mul ih
  -- Part 2: Pointwise Half A vs Half B dichotomy
  refine ⟨hcocycle, ?_⟩
  by_cases hA : ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ ‖dyn c m‖
  · left
    obtain ⟨η, hη, hlow_dyn⟩ := hA
    refine ⟨η, hη, hlow_dyn,
      fun C hC n hLow => low_critical_lower_of_dyn_lower hC hlow_dyn hLow, ?_⟩
    intro n hcrit0
    have hsub := hidden_deep_return_uniform_subdisk_collapse hh hcrit0
      (show (0 : ℝ) < Metric.infDist c Mᶜ / 2 by linarith) (by linarith)
    have hderiv0 : Tendsto (fun k => deriv (critical (n k)) c) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := hsub.2.1 ε hε
      refine ⟨K, fun k hk => ?_⟩
      simpa only [dist_zero_right] using hK k hk c (Metric.mem_closedBall_self (by positivity))
    have hdyn_inf : Tendsto (fun k => ‖dyn c (n k)‖) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro K
      have hpos : 0 < η / (2 * max 1 K) := div_pos hη (by positivity)
      have hcrit_norm : Tendsto (fun k => ‖critical (n k) c‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hcrit0.norm
      filter_upwards [hcrit_norm.eventually (gt_mem_nhds hpos)] with k hk
      have hsucc : η ≤ 2 * ‖critical (n k) c‖ * ‖dyn c (n k)‖ := by
        have h := hlow_dyn (n k + 1)
        rw [dyn_succ, norm_mul, norm_mul, Complex.norm_two] at h
        exact h
      have h2K : 0 < 2 * max 1 K := by positivity
      have hlt2 : 2 * ‖critical (n k) c‖ * max 1 K < η := by
        have h := (lt_div_iff₀ h2K).mp hk
        linarith
      by_contra hltK
      push Not at hltK
      have hleK : ‖dyn c (n k)‖ ≤ max 1 K := le_trans hltK.le (le_max_right _ _)
      have hmul : 2 * ‖critical (n k) c‖ * ‖dyn c (n k)‖ ≤
          2 * ‖critical (n k) c‖ * max 1 K :=
        mul_le_mul_of_nonneg_left hleK (by positivity)
      linarith
    have hpref0 : Tendsto (fun k => ∑ j ∈ Finset.range (n k + 1), (dyn c j)⁻¹) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hεη : 0 < ε * η := mul_pos hε hη
      have hdn : Tendsto (fun k => ‖deriv (critical (n k)) c‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hderiv0.norm
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hdn) (ε * η) hεη
      refine ⟨K, fun k hk => ?_⟩
      rw [dist_zero_right, ← derivative_ratio hnz (n k), norm_div]
      have hdk : ‖deriv (critical (n k)) c‖ < ε * η := by
        have h := hK k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
        exact h
      have hdyn_pos : 0 < ‖dyn c (n k)‖ := lt_of_lt_of_le hη (hlow_dyn (n k))
      rw [div_lt_iff₀ hdyn_pos]
      have hmul : ε * η ≤ ε * ‖dyn c (n k)‖ := mul_le_mul_of_nonneg_left (hlow_dyn (n k)) hε.le
      linarith
    exact ⟨hdyn_inf, hpref0⟩
  · right
    have hinf0 : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η := by
      intro η hη
      by_contra hall
      push Not at hall
      exact hA ⟨η, hη, hall⟩
    refine ⟨hinf0, fun C ε B K hC hε hB => ?_⟩
    have hdyn_eps := low_dyn_tendsto_zero_of_inf_dyn_zero hC hε hinf0
    have hdyn_B := low_dyn_tendsto_zero_of_inf_dyn_zero hC hB hinf0
    have hbar_K := low_barrier_total_unbounded_of_inf_dyn_zero_of_not_ample (M := K) hinf hnotA hC hB hinf0
    filter_upwards [hdyn_eps, hdyn_B, hbar_K] with n hneps hnB hnK hLow
    have hpoly_n := hlock1.2.1 c (Metric.mem_ball_self hR₀) (n + 1)
    have hbar_n := hlock2.2.2.2 (Nat.succ_pos n) (hnB hLow)
    exact ⟨by simpa [Nat.cast_add, Nat.cast_one] using hpoly_n, hneps hLow, hnK hLow, hbar_n.1, hbar_n.2.1, hbar_n.2.2⟩

/-- Original Theorem 4 (Cell 1 — Unconditional Sharp Constant-1 Polynomial Dynamical-Derivative
Floor and No-Located / No-DeepPoint at `c` on ALL of `MacroscopicWindowPeer`, covering BOTH
`StrictInteriorMacroscopicWindowPeer` and `BoundaryHuggingMacroscopicWindowPeer` without
`ThickAt`). -/
public theorem macroscopicWindowPeer_unconditional_polynomial_dyn_floor_and_no_deepPoint
    {c : ℂ} (hna : c ∉ attracting) (hmac : MacroscopicWindowPeer c) :
    (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖) ∧
    (∀ i : ℕ, ¬Surgery.Threshold.Located c i ∧ ¬Visits.DeepPoint c i) := by
  obtain ⟨U, r, _hr0, hper, hfreq⟩ :=
    macroscopicWindowPeer_margin_barrier_floor_and_multiplier_rate hna hmac
  have hpoly : ∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ := by
    intro i
    have hle_exp : ∀ A : ℝ, 0 < A →
        1 ≤ Real.exp A * (((i : ℝ) + 1) ^ 3 * ‖dyn c i‖) := by
      intro A hA
      have hbig : ∀ᶠ k in atTop,
          max (i + 1) (Nat.ceil (2 * 10 ^ 24 * (i : ℝ) / A) + 1) < period (U k) :=
        hper.eventually (eventually_gt_atTop _)
      obtain ⟨k, ⟨hrpos, _hp2, _hprox1, _hprox2, _hdist, _hgain1, _hgain2, _hper_eq,
        _hgap, _hbar, hlow, _hrate⟩, hk_big⟩ := (hfreq.and_eventually hbig).exists
      have hi_le : i ≤ period (U k) - 1 := by omega
      have hpm1_pos : (0 : ℝ) < ((period (U k) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < period (U k) - 1 by omega)
      have hpm1_ge : (Nat.ceil (2 * 10 ^ 24 * (i : ℝ) / A) : ℝ) ≤
          ((period (U k) - 1 : ℕ) : ℝ) := by
        have hnat : Nat.ceil (2 * 10 ^ 24 * (i : ℝ) / A) ≤ period (U k) - 1 := by omega
        exact_mod_cast hnat
      have hceil_ge : 2 * 10 ^ 24 * (i : ℝ) / A ≤ ((period (U k) - 1 : ℕ) : ℝ) :=
        le_trans (Nat.le_ceil _) hpm1_ge
      have hfrac_le : 2 * 10 ^ 24 * (i : ℝ) / ((period (U k) - 1 : ℕ) : ℝ) ≤ A := by
        rw [div_le_iff₀ hpm1_pos]
        have h1 := (div_le_iff₀ hA).mp hceil_ge
        linarith
      have hc_ball : c ∈ ball c (2 * r k) := Metric.mem_ball_self (by positivity)
      have hstep := hlow c hc_ball i hi_le
      have hexp_mono : Real.exp (2 * 10 ^ 24 * (i : ℝ) / ((period (U k) - 1 : ℕ) : ℝ)) ≤
          Real.exp A := Real.exp_le_exp.mpr hfrac_le
      have hv_nn : 0 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ := by positivity
      exact hstep.trans (mul_le_mul_of_nonneg_right hexp_mono hv_nn)
    by_contra hlt
    push Not at hlt
    set v : ℝ := ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖
    have hv_nonneg : 0 ≤ v := by positivity
    by_cases hv0 : v = 0
    · have h1 := hle_exp 1 one_pos
      rw [hv0, mul_zero] at h1
      linarith
    · have hv_pos : 0 < v := lt_of_le_of_ne hv_nonneg (Ne.symm hv0)
      have hinv : 1 < 1 / v := (one_lt_div hv_pos).mpr hlt
      set A : ℝ := Real.log (1 / v) / 2
      have hA_pos : 0 < A := div_pos (Real.log_pos hinv) two_pos
      have h1 := hle_exp A hA_pos
      have hexp_lt : Real.exp A < 1 / v := by
        have hlog_lt : A < Real.log (1 / v) := by
          dsimp only [A]
          linarith [Real.log_pos hinv]
        calc Real.exp A < Real.exp (Real.log (1 / v)) := Real.exp_lt_exp.mpr hlog_lt
          _ = 1 / v := Real.exp_log (by positivity)
      have hprod_lt : Real.exp A * v < 1 := by
        calc Real.exp A * v < (1 / v) * v := mul_lt_mul_of_pos_right hexp_lt hv_pos
          _ = 1 := one_div_mul_cancel hv_pos.ne'
      linarith
  have hnoloc : ∀ i : ℕ, ¬Surgery.Threshold.Located c i ∧ ¬Visits.DeepPoint c i := by
    obtain ⟨U', r', hwin', _hr0', hper', hfreq'⟩ := hmac
    have hnl : ∀ m : ℕ, ¬Surgery.Threshold.Located c m := by
      intro m hloc
      have hbig : ∀ᶠ k in atTop, m + 1 < period (U' k) :=
        hper'.eventually (eventually_gt_atTop (m + 1))
      obtain ⟨k, ⟨hrpos, hdist⟩, hwk, hkbig⟩ :=
        (hfreq'.and_eventually (hwin'.and hbig)).exists
      have hcl : Schottky.clear c (4 * r' k) (period (U' k) - 1) := by
        intro t ht j hj
        have ht_in : t ∈ ball (central (U' k)).val (8 * r' k) := by
          rw [Metric.mem_ball] at ht ⊢
          have htri := dist_triangle t c (central (U' k)).val
          linarith
        exact hwk.free t ht_in j hj
      have hsep := hloc.separation (by omega : m ≤ period (U' k) - 1) hcl hna
      simp only [dist_self, mul_zero, add_zero] at hsep
      linarith
    exact fun i => ⟨hnl i, fun hdp => hnl (914 * i) (Surgery.Threshold.deep hdp)⟩
  exact ⟨hpoly, hnoloc⟩

/-- Original Theorem 5 (Upgraded 5-Cell Equivalence for `volume {c | InfiniteReturns c} = 0`):
Equips Cell 1 with the unconditional polynomial dynamical-derivative floor and no-DeepPoint
exclusion, and equips Cells 4 & 5 on `Periods.hidden` pointwise with `Contacts.gain c → 0`,
the polynomial dynamical-derivative floor, and no-DeepPoint exclusion. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_hidden_margin_barrier_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroFreeCauchyMacroWindow c ∧
        MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c ∧ ¬Ample c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i)} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_hidden_not_ample_cells]
  have hcell1 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroFreeCauchyMacroWindow c ∧
        MacroscopicGainMarginLock c ∧ ¬Ample c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroFreeCauchyMacroWindow c ∧
        MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i)} := by
    ext c
    constructor
    · rintro ⟨hinf, hrb, hpeer, hmac, hsplit, hthick, hzf, hgm, hnotA⟩
      have hfl := macroscopicWindowPeer_unconditional_polynomial_dyn_floor_and_no_deepPoint
        hinf.exceptional_mem.2 hmac
      exact ⟨hinf, hrb, hpeer, hmac, hsplit, hthick, hzf, hgm, hnotA,
        fun i => ⟨hfl.1 i, (hfl.2 i).2⟩⟩
    · rintro ⟨hinf, hrb, hpeer, hmac, hsplit, hthick, hzf, hgm, hnotA, _⟩
      exact ⟨hinf, hrb, hpeer, hmac, hsplit, hthick, hzf, hgm, hnotA⟩
  have hcell4 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c ∧ ¬Ample c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, hpeer, hmic, hzd, hnotA⟩
      have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
      have hlock1 := hidden_unconditional_schottky_margin_and_no_deepPoint_lock hh
      have hlock2 := hidden_proximity_gain_and_barrier_escape_lock hh
      exact ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hlock2.2.2.1,
        fun i => ⟨hlock1.2.1 c (Metric.mem_ball_self hmax.1) i,
          (hlock1.2.2.1 c (Metric.mem_ball_self hmax.1) i).2⟩⟩
    · rintro ⟨hinf, hh, hpeer, hmic, hzd, hnotA, _, _⟩
      exact ⟨hinf, hh, hpeer, hmic, hzd, hnotA⟩
  have hcell5 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, humc, hmse, hzd, hnotA⟩
      have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
      have hlock1 := hidden_unconditional_schottky_margin_and_no_deepPoint_lock hh
      have hlock2 := hidden_proximity_gain_and_barrier_escape_lock hh
      exact ⟨hinf, hh, humc, hmse, hzd, hnotA, hlock2.2.2.1,
        fun i => ⟨hlock1.2.1 c (Metric.mem_ball_self hmax.1) i,
          (hlock1.2.2.1 c (Metric.mem_ball_self hmax.1) i).2⟩⟩
    · rintro ⟨hinf, hh, humc, hmse, hzd, hnotA, _, _⟩
      exact ⟨hinf, hh, humc, hmse, hzd, hnotA⟩
  rw [hcell1, hcell4, hcell5]

end

end MandelbrotArea.QuadTransferKoebeHiddenMarginBarrierBridge
