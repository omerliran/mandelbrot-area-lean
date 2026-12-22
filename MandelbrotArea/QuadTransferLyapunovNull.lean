module

public import MandelbrotArea.QuadTransferDensityNull
public import MandelbrotArea.QuadBandBoundary
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Lyapunov-Coupled Sparsity and Summable Deep-Return Measure-Zero Criteria

We strengthen `MandelbrotArea.QuadTransferDensityNull` in two independent directions:

1. **Exact dynamical-derivative coupling (`‖dyn c n‖` instead of `4 ^ n`)**:
   - At every `(K, 1)`-deep scale `n`, `‖rate c n‖ ≤ K * ‖dyn c n‖ * ∑_{j ≤ n} ‖deriv (critical j) c‖`
     and `stretch c n 0 ≤ log (2 * K) + log ‖dyn c n‖`.
   - Hence at every `Subexponential` parameter `c ∈ M`, `‖rate c n‖ ≤ ‖dyn c n‖ * r ^ n` eventually
     for every `r > 1`, replacing the global `4 ^ n` ceiling by the exact dynamical growth rate.
   - For a **single fixed** pair `(L, C)` depending only on `K` (independent of the density threshold `α`),
     every `Subexponential` parameter with zero upper Lyapunov exponent (`SubexponentialDyn c`) has
     **exact natural density `0`** of `(K, L, C)`-good scales (and complement density `1`).
   - When `‖dyn c n‖ ≤ B` is uniformly bounded, `GoodScale c K L C` satisfies the sharper
     `o(N / log N)` sparsity law `(card * log card) / N → 0`.
   - Consequently, the set of `InfiniteReturns` parameters with `SubexponentialDyn c` and any
     positive upper density of `GoodScale c K L C` (at fixed `L, C`) has planar measure zero.

2. **Nowicki–van Strien summability bridge (eliminating `Weight.energy` and the `Scale` floor)**:
   - At every `L`-deep return `n`, `Weight.energy c n ≤ (∑_{i < n} ‖dyn c (i + 1)‖⁻¹) / L ^ 2`.
   - Combined with `Rescaling.Span.Motion.floor` for `c ∉ attracting`, this promotes
     `DeepBoundedScale c K L' n` (`0 < n ∧ ‖model n c‖ ≤ K ∧ Contacts.Deep c n L'`) directly to
     `GoodScale c K L C n` whenever `∑_{i < n} ‖dyn c (i + 1)‖⁻¹ ≤ S` and `C * S ≤ L' ^ 2`.
   - This yields unconditional planar measure zero for `InfiniteReturns` parameters satisfying
     Nowicki–van Strien summability `Summable (fun i ↦ (‖dyn c (i + 1)‖)⁻¹)` with positive upper
     density of arbitrarily deep bounded-model returns, with no `Weight.energy` or `Scale` floor
     assumption.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real BigOperators Classical

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures
open Renorm.Visits.Rescaling.Span.Powers
open Renorm.Visits.QuadTransfer.Cutoff
open Renorm.Visits.QuadTransfer.Bands
open Renorm.Visits.QuadTransfer.Bands.Test.Prefix
open Renorm.Visits.QuadTransfer.Bands.Test.Ratio

/-- Zero upper Lyapunov exponent along the critical orbit: `‖dyn c n‖` grows subexponentially. -/
@[expose] public def SubexponentialDyn (c : ℂ) : Prop :=
  ∀ μ : ℝ, 1 < μ → ∀ᶠ n in atTop, ‖dyn c n‖ ≤ μ ^ n

/-- A positive time `n` with bounded rescaled model `‖model n c‖ ≤ K` and `L`-deep critical return,
requiring neither a `Weight.energy` bound nor a `Scale` lower bound. -/
@[expose] public def DeepBoundedScale (c : ℂ) (K L : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ‖model n c‖ ≤ K ∧ Contacts.Deep c n L

/-! ### 1. Exact `‖dyn c n‖`-coupled stretch and rate bounds -/

public lemma critical_lower_of_scale_dyn {c : ℂ} {n : ℕ} {K : ℝ}
    (hs : Scale c n ‖critical n c‖ K) :
    1 ≤ K * ‖dyn c n‖ * ‖critical n c‖ := by
  have hlow := hs.lower
  rw [model, norm_mul] at hlow
  linarith

public lemma dyn_ne_zero_of_scale {c : ℂ} {n : ℕ} {K : ℝ}
    (hs : Scale c n ‖critical n c‖ K) :
    dyn c n ≠ 0 := by
  intro h
  have hlow := critical_lower_of_scale_dyn hs
  rw [h, norm_zero, mul_zero, zero_mul] at hlow
  linarith

public lemma stretch_zero_le_log_dyn {c : ℂ} (hc : c ∈ M) {n : ℕ} {K : ℝ}
    (hs : Scale c n ‖critical n c‖ K) :
    stretch c n 0 ≤ Real.log (2 * K) + Real.log ‖dyn c n‖ := by
  have hcrit_pos : 0 < ‖critical n c‖ := norm_pos_iff.mpr hs.nz
  have hdyn_pos : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (dyn_ne_zero_of_scale hs)
  have hKpos : 0 < K := hs.pos
  have hc2 : ‖critical 0 c‖ ≤ 2 := critical_bound hc 0
  have hlow : 1 ≤ K * ‖dyn c n‖ * ‖critical n c‖ := critical_lower_of_scale_dyn hs
  have hratio : ‖critical 0 c‖ / ‖critical n c‖ ≤ (2 * K) * ‖dyn c n‖ := by
    rw [div_le_iff₀ hcrit_pos]
    calc ‖critical 0 c‖ ≤ 2 * 1 := by linarith
      _ ≤ 2 * (K * ‖dyn c n‖ * ‖critical n c‖) := by gcongr
      _ = (2 * K) * ‖dyn c n‖ * ‖critical n c‖ := by ring
  by_cases hc0 : ‖critical 0 c‖ = 0
  · exfalso
    have h0 : c = 0 := by simpa [critical] using norm_eq_zero.mp hc0
    have hcrit0 : ∀ k : ℕ, critical k 0 = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [critical, ih]
    exact hs.nz (by simpa [h0] using hcrit0 n)
  · have hpos : 0 < ‖critical 0 c‖ / ‖critical n c‖ :=
      div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc0)) hcrit_pos
    calc stretch c n 0 = Real.log (‖critical 0 c‖ / ‖critical n c‖) := rfl
      _ ≤ Real.log ((2 * K) * ‖dyn c n‖) := Real.log_le_log hpos hratio
      _ = Real.log (2 * K) + Real.log ‖dyn c n‖ :=
          Real.log_mul (by positivity) hdyn_pos.ne'

public lemma stretch_zero_le_linear_of_dyn_pow {c : ℂ} (hc : c ∈ M) {n : ℕ} {K lam : ℝ}
    (hs : Scale c n ‖critical n c‖ K) (hdyn : ‖dyn c n‖ ≤ lam ^ n) :
    stretch c n 0 ≤ Real.log (2 * K) + (n : ℝ) * Real.log lam := by
  have hdyn_pos : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (dyn_ne_zero_of_scale hs)
  have hlog : Real.log ‖dyn c n‖ ≤ Real.log (lam ^ n) := Real.log_le_log hdyn_pos hdyn
  rw [Real.log_pow] at hlog
  linarith [stretch_zero_le_log_dyn hc hs]

public lemma norm_rate_le_dyn_mul_sum_deriv {c : ℂ} {n : ℕ} {K : ℝ}
    (hs : Scale c n ‖critical n c‖ K) (hdeep : Contacts.Deep c n 1) :
    ‖rate c n‖ ≤ K * ‖dyn c n‖ * ∑ j ∈ Finset.range (n + 1), ‖deriv (critical j) c‖ := by
  have hcrit_pos : 0 < ‖critical n c‖ := norm_pos_iff.mpr hs.nz
  have hcrit_ge : ∀ j ≤ n, ‖critical n c‖ ≤ ‖critical j c‖ := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_rfl
    · simpa using hdeep j hlt
  have hcrit_ne : ∀ j ≤ n, critical j c ≠ 0 := fun j hj ↦
    norm_pos_iff.mp (hcrit_pos.trans_le (hcrit_ge j hj))
  have hlow : 1 ≤ K * ‖dyn c n‖ * ‖critical n c‖ := critical_lower_of_scale_dyn hs
  have hinv_le : (‖critical n c‖)⁻¹ ≤ K * ‖dyn c n‖ := by
    rw [inv_le_iff_one_le_mul₀' hcrit_pos]
    linarith
  rw [rate_eq_sum_velocity hcrit_ne]
  calc ‖∑ j ∈ Finset.range (n + 1), velocity c j‖
      ≤ ∑ j ∈ Finset.range (n + 1), ‖velocity c j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), ‖deriv (critical j) c‖ * (‖critical n c‖)⁻¹ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [velocity, norm_div, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ hcrit_pos (hcrit_ge j hjn)) (norm_nonneg _)
    _ = (‖critical n c‖)⁻¹ * ∑ j ∈ Finset.range (n + 1), ‖deriv (critical j) c‖ := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ (K * ‖dyn c n‖) * ∑ j ∈ Finset.range (n + 1), ‖deriv (critical j) c‖ := by
        refine mul_le_mul_of_nonneg_right hinv_le ?_
        exact Finset.sum_nonneg fun j _ ↦ norm_nonneg _

/-- Exact `‖dyn c n‖`-coupled upper bound on `‖rate c n‖` at every `Subexponential` parameter:
for every `r > 1`, eventually `‖rate c n‖ ≤ ‖dyn c n‖ * r ^ n` at all `(K, 1)`-deep scales. -/
public theorem norm_rate_upper_of_subexponential_dyn {c : ℂ}
    (hsub : Subexponential c) {K : ℝ} (hK : 1 ≤ K) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ n in atTop, Scale c n ‖critical n c‖ K → Contacts.Deep c n 1 →
      ‖rate c n‖ ≤ ‖dyn c n‖ * r ^ n := by
  let s : ℝ := (1 + r) / 2
  have hs1 : 1 < s := by dsimp [s]; linarith
  have hsr : s < r := by dsimp [s]; linarith
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hlim := hsub 1 s hs1
  simp only [iteratedDeriv_one] at hlim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually_lt_const zero_lt_one)
  let M₀ : ℝ := max 1 ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩
    fun j ↦ ‖deriv (critical j) c‖ / s ^ j)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hderiv_le : ∀ j : ℕ, ‖deriv (critical j) c‖ ≤ M₀ * s ^ j := by
    intro j
    by_cases hj : j < N₀
    · have hmem : j ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
      have hle : ‖deriv (critical j) c‖ / s ^ j ≤ M₀ :=
        le_trans (Finset.le_sup' (f := fun j ↦ ‖deriv (critical j) c‖ / s ^ j) hmem)
          (le_max_right _ _)
      exact (div_le_iff₀ (pow_pos hs_pos j)).mp hle
    · have hlt : ‖deriv (critical j) c‖ / s ^ j < 1 := hN₀ j (by omega)
      have hle : ‖deriv (critical j) c‖ / s ^ j ≤ M₀ :=
        hlt.le.trans (le_max_left _ _)
      exact (div_le_iff₀ (pow_pos hs_pos j)).mp hle
  let C₀ : ℝ := M₀ * K * (s / (s - 1))
  have hratio_lt : s / r < 1 := (div_lt_one hr_pos).mpr hsr
  have htend : Tendsto (fun n : ℕ ↦ C₀ * (s / r) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt).const_mul C₀
  filter_upwards [htend.eventually_lt_const zero_lt_one] with n hn hs hdeep
  have hsum_geom : ∑ j ∈ Finset.range (n + 1), s ^ j ≤ (s / (s - 1)) * s ^ n := by
    rw [geom_sum_eq (ne_of_gt hs1)]
    have hssub : 0 < s - 1 := sub_pos.mpr hs1
    rw [div_le_iff₀ hssub]
    have h1 : s ^ (n + 1) - 1 ≤ s ^ (n + 1) := by linarith
    have h2 : (s / (s - 1)) * s ^ n * (s - 1) = s ^ (n + 1) := by
      rw [pow_succ']
      field_simp [hssub.ne']
    linarith
  have hsum_deriv : ∑ j ∈ Finset.range (n + 1), ‖deriv (critical j) c‖ ≤
      M₀ * (s / (s - 1)) * s ^ n := by
    calc ∑ j ∈ Finset.range (n + 1), ‖deriv (critical j) c‖
        ≤ ∑ j ∈ Finset.range (n + 1), M₀ * s ^ j :=
          Finset.sum_le_sum fun j _ ↦ hderiv_le j
      _ = M₀ * ∑ j ∈ Finset.range (n + 1), s ^ j := by rw [← Finset.mul_sum]
      _ ≤ M₀ * ((s / (s - 1)) * s ^ n) := mul_le_mul_of_nonneg_left hsum_geom hM₀_pos.le
      _ = M₀ * (s / (s - 1)) * s ^ n := by ring
  have hfac : K * (M₀ * (s / (s - 1)) * s ^ n) ≤ r ^ n := by
    have hmul : C₀ * (s / r) ^ n * r ^ n ≤ 1 * r ^ n :=
      mul_le_mul_of_nonneg_right hn.le (pow_nonneg hr_pos.le n)
    have heq : C₀ * (s / r) ^ n * r ^ n = K * (M₀ * (s / (s - 1)) * s ^ n) := by
      rw [div_pow]
      dsimp [C₀]
      field_simp [(pow_pos hr_pos n).ne']
    linarith
  calc ‖rate c n‖
      ≤ K * ‖dyn c n‖ * ∑ j ∈ Finset.range (n + 1), ‖deriv (critical j) c‖ :=
        norm_rate_le_dyn_mul_sum_deriv hs hdeep
    _ ≤ K * ‖dyn c n‖ * (M₀ * (s / (s - 1)) * s ^ n) := by gcongr
    _ = ‖dyn c n‖ * (K * (M₀ * (s / (s - 1)) * s ^ n)) := by ring
    _ ≤ ‖dyn c n‖ * r ^ n := mul_le_mul_of_nonneg_left hfac (norm_nonneg _)

/-- Lyapunov-refined upper bound on `‖rate c n‖`: if `‖dyn c n‖ ≤ lam ^ n` eventually for
some `lam ≥ 1`, then `‖rate c n‖ ≤ b ^ n` eventually for every `b > lam`. -/
public theorem norm_rate_upper_of_lyapunov {c : ℂ}
    (hsub : Subexponential c) {K lam b : ℝ} (hK : 1 ≤ K) (hlam : 1 ≤ lam) (hb : lam < b)
    (hdyn : ∀ᶠ n in atTop, ‖dyn c n‖ ≤ lam ^ n) :
    ∀ᶠ n in atTop, Scale c n ‖critical n c‖ K → Contacts.Deep c n 1 →
      ‖rate c n‖ ≤ b ^ n := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hr : 1 < b / lam := (one_lt_div hlam_pos).mpr hb
  filter_upwards [norm_rate_upper_of_subexponential_dyn hsub hK hr, hdyn] with n hn hd hs hdeep
  have h1 := hn hs hdeep
  calc ‖rate c n‖ ≤ ‖dyn c n‖ * (b / lam) ^ n := h1
    _ ≤ lam ^ n * (b / lam) ^ n :=
        mul_le_mul_of_nonneg_right hd (pow_nonneg (by positivity) n)
    _ = b ^ n := by
        rw [div_pow]
        field_simp [(pow_pos hlam_pos n).ne']

/-- Velocity-ratio stability with Lyapunov-refined exponent `b > lam` (instead of `b > 4`). -/
public theorem goodScale_velocity_stability_of_lyapunov {K ε lam b : ℝ}
    (hK : 1 ≤ K) (hε : 0 < ε) (hlam : 1 ≤ lam) (hb : lam < b) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
      ∀ {c : ℂ}, c ∈ M → Subexponential c → (∀ᶠ n in atTop, ‖dyn c n‖ ≤ lam ^ n) →
        ∀ᶠ n in atTop, GoodScale c K L C n →
          ∀ i < n, ‖velocity c i - velocity c n‖ ≤ ε * stretch c n i * b ^ n := by
  obtain ⟨L, C, hL, hC, hrat⟩ := ratios hK hε
  refine ⟨L, C, hL, hC, ?_⟩
  intro c hc hsub hdyn
  have hc2 : ‖c‖ ≤ 2 := critical_bound hc 0
  filter_upwards [norm_rate_upper_of_lyapunov hsub hK hlam hb hdyn] with n hn hg i hi
  have h1 := hrat hc2 hg.2.1 hi hg.2.2.1 hg.2.2.2
  have hdeep1 : Contacts.Deep c n 1 := fun k hk ↦ by
    have hdk := hg.2.2.1 k hk
    have : 1 * ‖critical n c‖ ≤ L * ‖critical n c‖ := by gcongr; linarith
    exact this.trans hdk
  have hrate_le : ‖rate c n‖ ≤ b ^ n := hn hg.2.1 hdeep1
  have hstretch_nn : 0 ≤ stretch c n i := by
    have hcrit_pos : 0 < ‖critical n c‖ := norm_pos_iff.mpr hg.2.1.nz
    have hdi := hg.2.2.1 i hi
    have hge1 : 1 ≤ ‖critical i c‖ / ‖critical n c‖ := by
      rw [one_le_div hcrit_pos]
      have : (1 : ℝ) ≤ L := by linarith
      nlinarith
    exact Real.log_nonneg hge1
  exact h1.trans (mul_le_mul_of_nonneg_left hrate_le (mul_nonneg hε.le hstretch_nn))

/-! ### 2. Fixed-`(L, C)` small-Lyapunov and zero-Lyapunov exact zero-density theorems -/

/-- Helper extracting a strictly increasing chain `0 = i 0 < i 1 < ... < i m ≤ N` from a
finset `S ⊆ Icc 1 N` of good scales. -/
private lemma exists_goodScale_chain {c : ℂ} {K L C : ℝ} {N : ℕ}
    (S : Finset ℕ) (hS : S = (Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)) :
    ∃ i : Fin (S.card + 1) → ℕ,
      StrictMono i ∧ i 0 = 0 ∧
      (∀ j : Fin S.card, GoodScale c K L C (i j.succ)) ∧
      (∀ j : Fin S.card, i j.succ ≤ N) ∧
      (0 < S.card → S.card ≤ i (Fin.last S.card)) := by
  set m := S.card
  let e : Fin m ≃o S := S.orderIsoOfFin rfl
  let i : Fin (m + 1) → ℕ := Fin.cases 0 (fun j ↦ (e j : ℕ))
  have hi0 : i 0 = 0 := rfl
  have hi_succ : ∀ j : Fin m, i j.succ = (e j : ℕ) := fun j ↦ rfl
  have hmem : ∀ j : Fin m, i j.succ ∈ S := fun j ↦ (e j).2
  have hgood : ∀ j : Fin m, GoodScale c K L C (i j.succ) := fun j ↦ by
    have hm' := hmem j
    rw [hS, Finset.mem_filter] at hm'
    exact hm'.2
  have hleN : ∀ j : Fin m, i j.succ ≤ N := fun j ↦ by
    have hm' := hmem j
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hm'
    exact hm'.1.2
  have hpos : ∀ j : Fin m, 0 < i j.succ := fun j ↦ (hgood j).1
  have hmono : StrictMono i := by
    intro a b
    refine Fin.cases ?_ ?_ a
    · refine Fin.cases ?_ ?_ b
      · intro hab; exact (lt_irrefl _ hab).elim
      · intro j _; simpa [hi0, hi_succ] using hpos j
    · intro ja
      refine Fin.cases ?_ ?_ b
      · intro hab; exact (Fin.not_lt_zero _ hab).elim
      · intro jb hab
        have hlt : ja < jb := Fin.succ_lt_succ_iff.mp hab
        simpa [hi_succ] using e.strictMono hlt
  have hlast_ge : 0 < m → m ≤ i (Fin.last m) := fun _ ↦ by
    have hstep : ∀ k : Fin (m + 1), (k : ℕ) ≤ i k := by
      intro k
      induction k using Fin.induction with
      | zero => simp [hi0]
      | succ j ih =>
        have hlt : i j.castSucc < i j.succ := hmono j.castSucc_lt_succ
        simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
        omega
    simpa [Fin.val_last] using hstep (Fin.last m)
  exact ⟨i, hmono, hi0, hgood, hleN, hlast_ge⟩

/-- For every `K ≥ 1`, there exists a **single fixed** pair `(L, C)` (independent of `α`) such
that for every `α > 0`, there exists `lam > 1` for which every `Subexponential` parameter
`c ∈ M` with `∀ᶠ n, ‖dyn c n‖ ≤ lam ^ n` has upper natural density `< α` of `GoodScale c K L C`. -/
public theorem goodScale_count_eventually_lt_of_lyapunov {K : ℝ} (hK : 1 ≤ K) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
      ∀ {α : ℝ}, 0 < α →
        ∃ lam : ℝ, 1 < lam ∧
          ∀ {c : ℂ}, c ∈ M → Subexponential c → (∀ᶠ n in atTop, ‖dyn c n‖ ≤ lam ^ n) →
            ∀ᶠ (N : ℕ) in atTop,
              (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ) < α * (N : ℝ) := by
  obtain ⟨L, C, hL, hC, hchain⟩ := rate_chain_lower_bound hK one_pos
  refine ⟨L, C, hL, hC, ?_⟩
  intro α hα
  let q : ℕ := ⌈1 / α⌉₊ + 1
  have hq_pos : 0 < q := Nat.succ_pos _
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hq_ge : 1 / α ≤ (q : ℝ) :=
    (Nat.le_ceil (1 / α)).trans (by exact_mod_cast Nat.le_succ _)
  let δ : ℝ := min (1 / (2 * (q : ℝ))) (α / (8 * Real.exp 1))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  let lam : ℝ := Real.exp δ
  have hlam1 : 1 < lam := Real.one_lt_exp_iff.mpr hδ_pos
  have hlam_pos : 0 < lam := Real.exp_pos δ
  have hlog_lam : Real.log lam = δ := Real.log_exp δ
  refine ⟨lam, hlam1, ?_⟩
  intro c hc hsub hdyn
  by_cases hc0 : c = 0
  · refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hempty : (Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _ hg
      have hcrit0 : ∀ k : ℕ, critical k 0 = 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => simp [critical, ih]
      exact hg.2.1.nz (by simpa [hc0] using hcrit0 n)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hc2 : ‖c‖ ≤ 2 := critical_bound hc 0
  have hlam_sq : lam < lam ^ 2 := by nlinarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (norm_rate_upper_of_lyapunov hsub hK hlam1.le hlam_sq hdyn)
  obtain ⟨N_d, hN_d⟩ := eventually_atTop.mp hdyn
  let N₂ : ℕ := max (max (max N₁ N_d) 2) (⌈Real.log (2 * K) / δ⌉₊ + 1)
  refine eventually_atTop.mpr ⟨⌈(N₂ : ℝ) / α⌉₊ + 1, fun N hN ↦ ?_⟩
  by_contra hge
  push Not at hge
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)
  set m : ℕ := S.card
  have hm_real : α * (N : ℝ) ≤ (m : ℝ) := hge
  have hN_ge_N2_div : (N₂ : ℝ) / α ≤ (N : ℝ) := by
    have : (⌈(N₂ : ℝ) / α⌉₊ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.le_of_lt (Nat.lt_of_succ_le hN))
    exact (Nat.le_ceil _).trans this
  have hN2_le_m : (N₂ : ℝ) ≤ (m : ℝ) := by
    have h1 : (N₂ : ℝ) ≤ α * (N : ℝ) := by
      have := (div_le_iff₀ hα).mp hN_ge_N2_div
      linarith
    exact h1.trans hm_real
  have hN2_le_m_nat : N₂ ≤ m := by exact_mod_cast hN2_le_m
  have hm_ge2 : 2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN2_le_m_nat
  have hm_pos : 0 < m := by omega
  obtain ⟨i, hmono, hi0, hgood, hleN, hlast_ge⟩ := exists_goodScale_chain S rfl
  let n : ℕ := i (Fin.last m)
  have hm_le_n : m ≤ n := hlast_ge hm_pos
  have hn_le_N : n ≤ N := by
    have : i (Fin.last m) = i (Fin.mk (m - 1) (by omega)).succ := by
      congr 1; ext; simp; omega
    rw [show n = i (Fin.last m) from rfl, this]
    exact hleN _
  have hn_ge_N1 : N₁ ≤ n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
      (le_trans hN2_le_m_nat hm_le_n)
  have hn_ge_Nd : N_d ≤ n :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
      (le_trans hN2_le_m_nat hm_le_n)
  have hn_good : GoodScale c K L C n := by
    have : i (Fin.last m) = i (Fin.mk (m - 1) (by omega)).succ := by
      congr 1; ext; simp; omega
    rw [show n = i (Fin.last m) from rfl, this]
    exact hgood _
  have hdeep1 : Contacts.Deep c n 1 := fun k hk ↦ by
    have hdk := hn_good.2.2.1 k hk
    have : 1 * ‖critical n c‖ ≤ L * ‖critical n c‖ := by gcongr; linarith
    exact this.trans hdk
  have hrate_upper : ‖rate c n‖ ≤ (lam ^ 2) ^ n := hN₁ n hn_ge_N1 hn_good.2.1 hdeep1
  have hrate_lower :
      (1 / ‖c‖) * ((m : ℝ) / (1 * stretch c n 0)) ^ m ≤ ‖rate c n‖ :=
    hchain i hc2 hc0 hm_pos hmono hi0 hgood
  have hstretch_pos : 0 < stretch c n 0 := by
    have hcrit_pos : 0 < ‖critical n c‖ := norm_pos_iff.mpr hn_good.2.1.nz
    have hdn0 : L * ‖critical n c‖ ≤ ‖critical 0 c‖ := hn_good.2.2.1 0 hn_good.1
    have hgt1 : 1 < ‖critical 0 c‖ / ‖critical n c‖ := by
      rw [one_lt_div hcrit_pos]
      have : (1 : ℝ) < L := by linarith
      nlinarith
    exact Real.log_pos hgt1
  have hstretch_le : stretch c n 0 ≤ 2 * (N : ℝ) * δ := by
    have hlin := stretch_zero_le_linear_of_dyn_pow hc hn_good.2.1 (hN_d n hn_ge_Nd)
    rw [hlog_lam] at hlin
    have hn_ge_log : Real.log (2 * K) / δ ≤ (n : ℝ) := by
      have h1 : ⌈Real.log (2 * K) / δ⌉₊ ≤ n :=
        le_trans (le_trans (Nat.le_succ _) (le_max_right _ _)) (le_trans hN2_le_m_nat hm_le_n)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hlog_le : Real.log (2 * K) ≤ (n : ℝ) * δ := by
      rwa [div_le_iff₀ hδ_pos] at hn_ge_log
    have hn_real : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_le_N
    nlinarith
  have hlam_sq_q_le : (lam ^ 2) ^ q ≤ Real.exp 1 := by
    have hpow : (lam ^ 2) ^ q = Real.exp (2 * (q : ℝ) * δ) := by
      dsimp [lam]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow]
    apply Real.exp_le_exp.mpr
    have hδ1 : δ ≤ 1 / (2 * (q : ℝ)) := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_left hδ1 (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))
    have hcancel : 2 * (q : ℝ) * (1 / (2 * (q : ℝ))) = 1 := by field_simp [hq_real_pos.ne']
    linarith
  have hbase_ge : 4 * (lam ^ 2) ^ q ≤ (m : ℝ) / (1 * stretch c n 0) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < m := hm_pos
      have : 0 < N := lt_of_lt_of_le hm_pos (le_trans hm_le_n hn_le_N)
      exact Nat.cast_pos.mpr this
    have hδ2 : δ ≤ α / (8 * Real.exp 1) := min_le_right _ _
    have h8exp : 4 * Real.exp 1 ≤ α / (2 * δ) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * δ)]
      have hmul := mul_le_mul_of_nonneg_left hδ2 (by positivity : (0 : ℝ) ≤ 8 * Real.exp 1)
      have hcancel : 8 * Real.exp 1 * (α / (8 * Real.exp 1)) = α := by
        field_simp [(Real.exp_pos 1).ne']
      linarith
    calc 4 * (lam ^ 2) ^ q
        ≤ 4 * Real.exp 1 := by gcongr
      _ ≤ α / (2 * δ) := h8exp
      _ = (α * (N : ℝ)) / (2 * (N : ℝ) * δ) := by
          field_simp [hN_pos.ne', hδ_pos.ne']
      _ ≤ (m : ℝ) / (2 * (N : ℝ) * δ) :=
          div_le_div_of_nonneg_right hm_real (by positivity)
      _ ≤ (m : ℝ) / (1 * stretch c n 0) := by
          rw [one_mul]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) hstretch_pos hstretch_le
  have hN_le_qm : N ≤ q * m := by
    have h1 : (N : ℝ) ≤ (q : ℝ) * (m : ℝ) := by
      calc (N : ℝ) = (1 / α) * (α * (N : ℝ)) := by field_simp [hα.ne']
        _ ≤ (q : ℝ) * (m : ℝ) := by gcongr
    exact_mod_cast h1
  have hpow_upper : (lam ^ 2) ^ n ≤ ((lam ^ 2) ^ q) ^ m := by
    have hlam2_ge1 : (1 : ℝ) ≤ lam ^ 2 := by nlinarith
    calc (lam ^ 2) ^ n ≤ (lam ^ 2) ^ (q * m) :=
          pow_le_pow_right₀ hlam2_ge1 (le_trans hn_le_N hN_le_qm)
      _ = ((lam ^ 2) ^ q) ^ m := pow_mul (lam ^ 2) q m
  have hhalf_le : (1 : ℝ) / 2 ≤ 1 / ‖c‖ := by
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    exact one_div_le_one_div_of_le hcpos hc2
  have h4m_gt2 : (2 : ℝ) < (4 : ℝ) ^ m := by
    have h1 : (4 : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm_ge2
    linarith [show (4 : ℝ) ^ 2 = 16 by norm_num]
  have hcontra : (lam ^ 2) ^ n < ‖rate c n‖ := by
    calc (lam ^ 2) ^ n
        ≤ ((lam ^ 2) ^ q) ^ m := hpow_upper
      _ = (1 / 2) * 2 * ((lam ^ 2) ^ q) ^ m := by ring
      _ < (1 / 2) * (4 : ℝ) ^ m * ((lam ^ 2) ^ q) ^ m := by
          have hpos : 0 < ((lam ^ 2) ^ q) ^ m := by positivity
          nlinarith
      _ = (1 / 2) * (4 * (lam ^ 2) ^ q) ^ m := by rw [mul_pow]; ring
      _ ≤ (1 / ‖c‖) * ((m : ℝ) / (1 * stretch c n 0)) ^ m := by
          refine mul_le_mul hhalf_le (pow_le_pow_left₀ (by positivity) hbase_ge m)
            (by positivity) (by positivity)
      _ ≤ ‖rate c n‖ := hrate_lower
  exact hcontra.not_ge hrate_upper

/-- Exact zero natural density of `GoodScale c K L C` at a **single fixed** pair `(L, C)`
for every `Subexponential` parameter `c ∈ M` with zero upper Lyapunov exponent. -/
public theorem goodScale_density_zero_of_subexponential_dyn {K : ℝ} (hK : 1 ≤ K) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
      ∀ {c : ℂ}, c ∈ M → Subexponential c → SubexponentialDyn c →
        Tendsto
          (fun N : ℕ ↦
            (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ) / (N : ℝ))
          atTop (𝓝 0) := by
  obtain ⟨L, C, hL, hC, hlyap⟩ := goodScale_count_eventually_lt_of_lyapunov hK
  refine ⟨L, C, hL, hC, ?_⟩
  intro c hc hsub hsubdyn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨lam, hlam, hev⟩ := hlyap hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev hc hsub (hsubdyn lam hlam))
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hN))
  have hlt := hN₀ N (le_trans (le_max_left _ _) hN)
  have hnn : 0 ≤ (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ) / (N : ℝ) := by
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, div_lt_iff₀ hN_pos]
  exact hlt

/-- Complement density `1` at fixed `(L, C)` for every zero-Lyapunov `Subexponential` parameter. -/
public theorem goodScale_complement_density_one_of_subexponential_dyn {K : ℝ} (hK : 1 ≤ K) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
      ∀ {c : ℂ}, c ∈ M → Subexponential c → SubexponentialDyn c →
        Tendsto
          (fun N : ℕ ↦
            (((Finset.Icc 1 N).filter (fun n ↦ ¬ GoodScale c K L C n)).card : ℝ) / (N : ℝ))
          atTop (𝓝 1) := by
  obtain ⟨L, C, hL, hC, hzero⟩ := goodScale_density_zero_of_subexponential_dyn hK
  refine ⟨L, C, hL, hC, ?_⟩
  intro c hc hsub hsubdyn
  have h0 := hzero hc hsub hsubdyn
  have h1 : Tendsto
      (fun N : ℕ ↦ 1 - (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h0
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpart : ((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card +
      ((Finset.Icc 1 N).filter (fun n ↦ ¬ GoodScale c K L C n)).card = (Finset.Icc 1 N).card :=
    Finset.card_filter_add_card_filter_not _
  have hcard : (Finset.Icc 1 N).card = N := by simp
  have hpart_real :
      (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ) +
      (((Finset.Icc 1 N).filter (fun n ↦ ¬ GoodScale c K L C n)).card : ℝ) = (N : ℝ) := by
    exact_mod_cast (hpart.trans hcard)
  field_simp [hN_pos.ne']
  linarith

/-- Lebesgue-a.e. `c ∈ M` with zero upper Lyapunov exponent has exact natural density `0` of
`(K, L, C)`-good scales at a single fixed `(L, C)`. -/
public theorem ae_goodScale_density_zero_of_subexponential_dyn {K : ℝ} (hK : 1 ≤ K) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
      ∀ᵐ c ∂volume.restrict M,
        SubexponentialDyn c →
          Tendsto
            (fun N : ℕ ↦
              (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ) / (N : ℝ))
            atTop (𝓝 0) := by
  obtain ⟨L, C, hL, hC, hzero⟩ := goodScale_density_zero_of_subexponential_dyn hK
  refine ⟨L, C, hL, hC, ?_⟩
  filter_upwards [ae_restrict_mem M_measurable, slow_ae M Subset.rfl M_measurable]
    with c hc hsub hsubdyn
  exact hzero hc hsub hsubdyn

/-- Unconditional planar measure zero of zero-Lyapunov `InfiniteReturns` parameters with any
positive upper density of `GoodScale c K L C` at a single fixed pair `(L, C)`. -/
public theorem infiniteReturns_subexponentialDyn_positive_density_null {K : ℝ} (hK : 1 ≤ K) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ SubexponentialDyn c ∧
        ∃ α : ℝ, 0 < α ∧ ∃ᶠ (N : ℕ) in atTop,
          α * (N : ℝ) ≤
            (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ)} = 0 := by
  obtain ⟨L, C, hL, hC, hae⟩ := ae_goodScale_density_zero_of_subexponential_dyn hK
  refine ⟨L, C, hL, hC, ?_⟩
  have hzero : volume ({c : ℂ | c ∈ M ∧
      ¬ (SubexponentialDyn c →
        Tendsto
          (fun N : ℕ ↦
            (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ) / (N : ℝ))
          atTop (𝓝 0))}) = 0 := by
    have h1 : volume.restrict M {c : ℂ |
        ¬ (SubexponentialDyn c →
          Tendsto
            (fun N : ℕ ↦
              (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ) / (N : ℝ))
            atTop (𝓝 0))} = 0 := ae_iff.mp hae
    rwa [Measure.restrict_apply' M_measurable, Set.inter_comm] at h1
  refine measure_mono_null ?_ hzero
  rintro c ⟨hinf, hsubdyn, α, hα, hfreq⟩
  refine ⟨hinf.exceptional_mem.1, ?_⟩
  intro himp
  have htend := himp hsubdyn
  have hev : ∀ᶠ N : ℕ in atTop,
      (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ) < α * (N : ℝ) := by
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp htend α hα), eventually_ge_atTop 1] with N hdist hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hnn : 0 ≤ (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ) / (N : ℝ) := by
      positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, div_lt_iff₀ hN_pos] at hdist
    exact hdist
  obtain ⟨N, hle, hlt⟩ := (hfreq.and_eventually hev).exists
  exact hlt.not_ge hle

/-- Sharper `o(N / log N)` sparsity when `‖dyn c n‖ ≤ B` is uniformly bounded:
for a fixed `(L, C)`, `(card * log card) / N → 0`. -/
public theorem goodScale_count_mul_log_tendsto_zero_of_bounded_dyn {K : ℝ} (hK : 1 ≤ K) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
      ∀ {c : ℂ} {B : ℝ}, c ∈ M → Subexponential c → 1 ≤ B → (∀ n : ℕ, ‖dyn c n‖ ≤ B) →
        Tendsto
          (fun N : ℕ ↦
            let m : ℝ := (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ)
            m * Real.log m / (N : ℝ))
          atTop (𝓝 0) := by
  obtain ⟨L, C, hL, hC, hchain⟩ := rate_chain_lower_bound hK one_pos
  refine ⟨L, C, hL, hC, ?_⟩
  intro c B hc hsub hB hdynB
  have hsubdyn : SubexponentialDyn c := by
    intro μ hμ
    have htend : Tendsto (fun n : ℕ ↦ B * (μ⁻¹) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hμ)).const_mul B
    filter_upwards [htend.eventually_lt_const zero_lt_one] with n hn
    have hμn : 0 < μ ^ n := pow_pos (zero_lt_one.trans hμ) n
    have hmul : B * (μ⁻¹) ^ n * μ ^ n ≤ 1 * μ ^ n :=
      mul_le_mul_of_nonneg_right hn.le hμn.le
    rw [inv_pow, mul_assoc, inv_mul_cancel₀ hμn.ne', mul_one, one_mul] at hmul
    exact (hdynB n).trans hmul
  by_cases hc0 : c = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    have hempty : (Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _ hg
      have hcrit0 : ∀ k : ℕ, critical k 0 = 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => simp [critical, ih]
      exact hg.2.1.nz (by simpa [hc0] using hcrit0 n)
    simp [hempty]
  have hc2 : ‖c‖ ≤ 2 := critical_bound hc 0
  -- First note m(N) / N → 0 via the same chain bound with lam = exp δ, or directly from our bound!
  let S₀ : ℝ := Real.log (2 * K) + Real.log B + 1
  have hS₀_ge1 : 1 ≤ S₀ := by
    have h1 : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log B := Real.log_nonneg hB
    dsimp [S₀]; linarith
  have hS₀_pos : 0 < S₀ := zero_lt_one.trans_le hS₀_ge1
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose r > 1 with log r < ε / 4
  let r : ℝ := Real.exp (ε / 4)
  have hr1 : 1 < r := Real.one_lt_exp_iff.mpr (by positivity)
  have hlog_r : Real.log r = ε / 4 := Real.log_exp (ε / 4)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (norm_rate_upper_of_subexponential_dyn hsub hK hr1)
  -- For any m ≥ 1, if m ≥ N₁ and m ≥ ⌈S₀ * exp (4 * log S₀ / ε)⌉... simpler:
  -- Show m * log m ≤ m * log S₀ + log (2 * B) + N * (ε / 4) whenever m ≥ N₁ + 1.
  -- Also note m * log S₀ / N ≤ (m * log m) / (2 * N) whenever m ≥ S₀ ^ 2!
  let M_cut : ℕ := max (max N₁ 2) (⌈S₀ ^ 2⌉₊ + 1)
  -- Also pick N_big so that (M_cut * log M_cut + log (2 * B)) / N < ε / 4
  let C_small : ℝ := (M_cut : ℝ) * Real.log (M_cut : ℝ) + Real.log (2 * B) + 1
  have hC_small_pos : 0 < C_small := by
    have hM2 : (2 : ℝ) ≤ (M_cut : ℝ) := by
      exact_mod_cast le_trans (le_max_right N₁ 2) (le_max_left _ _)
    have h1 : 0 ≤ Real.log (M_cut : ℝ) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
    dsimp [C_small]; positivity
  refine ⟨max 1 (⌈4 * C_small / ε⌉₊ + 1), fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hN))
  have hC_div_lt : C_small / (N : ℝ) < ε / 4 := by
    have h1 : 4 * C_small / ε < (N : ℝ) := by
      have hceil : (⌈4 * C_small / ε⌉₊ : ℝ) < (N : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hN)
      exact lt_of_le_of_lt (Nat.le_ceil _) hceil
    rw [div_lt_iff₀ hN_pos]
    have := (div_lt_iff₀ hε).mp h1
    linarith
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)
  set m : ℕ := S.card
  have hnn : 0 ≤ (m : ℝ) * Real.log (m : ℝ) / (N : ℝ) := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · simp [hm0]
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
      have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
      positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  by_cases hm_small : m ≤ M_cut
  · have hm_log_le : (m : ℝ) * Real.log (m : ℝ) ≤ (M_cut : ℝ) * Real.log (M_cut : ℝ) := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · simp only [hm0, Nat.cast_zero, zero_mul]
        have hM2 : (2 : ℝ) ≤ (M_cut : ℝ) := by
          exact_mod_cast le_trans (le_max_right N₁ 2) (le_max_left _ _)
        have : 0 ≤ Real.log (M_cut : ℝ) := Real.log_nonneg (by linarith)
        positivity
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmpos
        have hm_le : (m : ℝ) ≤ (M_cut : ℝ) := by exact_mod_cast hm_small
        have h1 : Real.log (m : ℝ) ≤ Real.log (M_cut : ℝ) := Real.log_le_log hm_pos hm_le
        have hM2 : (2 : ℝ) ≤ (M_cut : ℝ) := by
          exact_mod_cast le_trans (le_max_right N₁ 2) (le_max_left _ _)
        have h2 : 0 ≤ Real.log (M_cut : ℝ) := Real.log_nonneg (by linarith)
        calc (m : ℝ) * Real.log (m : ℝ) ≤ (m : ℝ) * Real.log (M_cut : ℝ) := by gcongr
          _ ≤ (M_cut : ℝ) * Real.log (M_cut : ℝ) := by gcongr
    have hle_C : (m : ℝ) * Real.log (m : ℝ) ≤ C_small := by
      have hlog2B : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
      dsimp [C_small]; linarith
    calc (m : ℝ) * Real.log (m : ℝ) / (N : ℝ)
        ≤ C_small / (N : ℝ) := div_le_div_of_nonneg_right hle_C hN_pos.le
      _ < ε / 4 := hC_div_lt
      _ < ε := by linarith
  · push Not at hm_small
    have hm_ge_N1 : N₁ ≤ m :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm_small.le
    have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm_small
    have hm_ge_S0sq : S₀ ^ 2 ≤ (m : ℝ) := by
      have h1 : ⌈S₀ ^ 2⌉₊ ≤ m :=
        le_trans (le_trans (Nat.le_succ _) (le_max_right _ _)) hm_small.le
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    obtain ⟨i, hmono, hi0, hgood, hleN, hlast_ge⟩ := exists_goodScale_chain S rfl
    let n : ℕ := i (Fin.last m)
    have hm_le_n : m ≤ n := hlast_ge hm_pos
    have hn_le_N : n ≤ N := by
      have : i (Fin.last m) = i (Fin.mk (m - 1) (by omega)).succ := by
        congr 1; ext; simp; omega
      rw [show n = i (Fin.last m) from rfl, this]
      exact hleN _
    have hn_good : GoodScale c K L C n := by
      have : i (Fin.last m) = i (Fin.mk (m - 1) (by omega)).succ := by
        congr 1; ext; simp; omega
      rw [show n = i (Fin.last m) from rfl, this]
      exact hgood _
    have hdeep1 : Contacts.Deep c n 1 := fun k hk ↦ by
      have hdk := hn_good.2.2.1 k hk
      have : 1 * ‖critical n c‖ ≤ L * ‖critical n c‖ := by gcongr; linarith
      exact this.trans hdk
    have hrate_upper : ‖rate c n‖ ≤ B * r ^ N := by
      have h1 := hN₁ n (le_trans hm_ge_N1 hm_le_n) hn_good.2.1 hdeep1
      have h2 : r ^ n ≤ r ^ N := pow_le_pow_right₀ hr1.le hn_le_N
      calc ‖rate c n‖ ≤ ‖dyn c n‖ * r ^ n := h1
        _ ≤ B * r ^ N := mul_le_mul (hdynB n) h2 (by positivity) (by positivity)
    have hrate_lower : (1 / ‖c‖) * ((m : ℝ) / (1 * stretch c n 0)) ^ m ≤ ‖rate c n‖ :=
      hchain i hc2 hc0 hm_pos hmono hi0 hgood
    have hstretch_pos : 0 < stretch c n 0 := by
      have hcrit_pos : 0 < ‖critical n c‖ := norm_pos_iff.mpr hn_good.2.1.nz
      have hdn0 : L * ‖critical n c‖ ≤ ‖critical 0 c‖ := hn_good.2.2.1 0 hn_good.1
      have hgt1 : 1 < ‖critical 0 c‖ / ‖critical n c‖ := by
        rw [one_lt_div hcrit_pos]
        have : (1 : ℝ) < L := by linarith
        nlinarith
      exact Real.log_pos hgt1
    have hstretch_le : stretch c n 0 ≤ S₀ := by
      have h1 := stretch_zero_le_log_dyn hc hn_good.2.1
      have hdyn_pos : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (dyn_ne_zero_of_scale hn_good.2.1)
      have h2 : Real.log ‖dyn c n‖ ≤ Real.log B := Real.log_le_log hdyn_pos (hdynB n)
      dsimp [S₀]; linarith
    have hpow_le : ((m : ℝ) / S₀) ^ m ≤ 2 * B * r ^ N := by
      have hbase : (m : ℝ) / S₀ ≤ (m : ℝ) / (1 * stretch c n 0) := by
        rw [one_mul]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) hstretch_pos hstretch_le
      have hhalf : (1 : ℝ) / 2 ≤ 1 / ‖c‖ :=
        one_div_le_one_div_of_le (norm_pos_iff.mpr hc0) hc2
      have hcomb : (1 / 2) * ((m : ℝ) / S₀) ^ m ≤ B * r ^ N := by
        calc (1 / 2) * ((m : ℝ) / S₀) ^ m
            ≤ (1 / ‖c‖) * ((m : ℝ) / (1 * stretch c n 0)) ^ m :=
              mul_le_mul hhalf (pow_le_pow_left₀ (by positivity) hbase m)
                (by positivity) (by positivity)
          _ ≤ ‖rate c n‖ := hrate_lower
          _ ≤ B * r ^ N := hrate_upper
      linarith
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hlog_ineq : (m : ℝ) * (Real.log (m : ℝ) - Real.log S₀) ≤
        Real.log (2 * B) + (N : ℝ) * (ε / 4) := by
      have hlhs_pos : 0 < ((m : ℝ) / S₀) ^ m := by positivity
      have hlog := Real.log_le_log hlhs_pos hpow_le
      rw [Real.log_pow, Real.log_div hm_real_pos.ne' hS₀_pos.ne',
        Real.log_mul (by positivity) (by positivity), Real.log_pow, hlog_r] at hlog
      exact hlog
    have hlogS0_le : Real.log S₀ ≤ Real.log (m : ℝ) / 2 := by
      have h1 : Real.log (S₀ ^ 2) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by positivity) hm_ge_S0sq
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith
    have hhalf_mlogm : (m : ℝ) * Real.log (m : ℝ) / 2 ≤
        Real.log (2 * B) + (N : ℝ) * (ε / 4) := by
      nlinarith
    have hlog2B_le_C : Real.log (2 * B) ≤ C_small := by
      have hM2 : (2 : ℝ) ≤ (M_cut : ℝ) := by
        exact_mod_cast le_trans (le_max_right N₁ 2) (le_max_left _ _)
      have : 0 ≤ Real.log (M_cut : ℝ) := Real.log_nonneg (by linarith)
      dsimp [C_small]; nlinarith
    have hdiv : (m : ℝ) * Real.log (m : ℝ) / (N : ℝ) ≤ 2 * (C_small / (N : ℝ)) + ε / 2 := by
      rw [div_le_iff₀ hN_pos]
      have : 2 * (C_small / (N : ℝ)) * (N : ℝ) = 2 * C_small := by field_simp [hN_pos.ne']
      nlinarith
    linarith

/-! ### 3. Nowicki–van Strien summability bridge: eliminating `Weight.energy` and `Scale` floor -/

/-- At every `L`-deep critical return, `Weight.energy c n` is bounded by `L⁻²` times the
partial Nowicki–van Strien sum `∑_{i < n} ‖dyn c (i + 1)‖⁻¹`. -/
public lemma weight_energy_le_div_sq_of_deep {c : ℂ} {n : ℕ} {L : ℝ}
    (hL : 0 < L) (hdeep : Contacts.Deep c n L) (hnz : critical n c ≠ 0) :
    Weight.energy c n ≤ (∑ i ∈ Finset.range n, (‖dyn c (i + 1)‖)⁻¹) / L ^ 2 := by
  have hcrit_pos : 0 < ‖critical n c‖ := norm_pos_iff.mpr hnz
  rw [Weight.energy, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hdi : L * ‖critical n c‖ ≤ ‖critical i c‖ := hdeep i hin
  have hci_pos : 0 < ‖critical i c‖ := lt_of_lt_of_le (mul_pos hL hcrit_pos) hdi
  have hratio : ‖critical n c‖ / ‖critical i c‖ ≤ L⁻¹ := by
    rw [div_le_iff₀ hci_pos, inv_mul_eq_div, le_div_iff₀ hL]
    linarith
  have hsq : (‖critical n c‖ / ‖critical i c‖) ^ 2 ≤ (L ^ 2)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hratio 2
  rw [Weight.term, div_eq_mul_inv, mul_comm ((‖dyn c (i + 1)‖)⁻¹)]
  exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (norm_nonneg _))

/-- For `c ∉ attracting`, combining `Rescaling.Span.Motion.floor` with the partial
Nowicki–van Strien sum promotes `DeepBoundedScale c K L' n` directly to `GoodScale c K L C n`. -/
public lemma goodScale_of_nonattracting_deep_summable {c : ℂ} {n : ℕ} {K L C S L' : ℝ}
    (hna : c ∉ attracting) (hK : 1024 ≤ K) (hL : 1000 ≤ L) (hC : 0 ≤ C) (hLL' : L ≤ L')
    (hCS : C * S ≤ L' ^ 2)
    (hsum : ∑ i ∈ Finset.range n, (‖dyn c (i + 1)‖)⁻¹ ≤ S)
    (hdb : DeepBoundedScale c K L' n) :
    GoodScale c K L C n := by
  have hL'_pos : 0 < L' := by linarith
  have hdeepL : Contacts.Deep c n L := fun k hk ↦
    (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _)).trans (hdb.2.2 k hk)
  have hdeep1000 : Contacts.Deep c n 1000 := fun k hk ↦
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans (hdeepL k hk)
  have hfloor : 1 / 1024 < ‖model n c‖ := Rescaling.Span.Motion.floor hna hdeep1000
  have hlow : 1 ≤ K * ‖model n c‖ := by
    have h1 : 1 ≤ 1024 * ‖model n c‖ := by linarith
    linarith only [h1, mul_le_mul_of_nonneg_right hK (norm_nonneg (model n c))]
  have hscale : Scale c n ‖critical n c‖ K :=
    ⟨by linarith, rfl, hdb.2.1, hlow⟩
  have henergy : Weight.energy c n ≤ S / L' ^ 2 := by
    calc Weight.energy c n
        ≤ (∑ i ∈ Finset.range n, (‖dyn c (i + 1)‖)⁻¹) / L' ^ 2 :=
          weight_energy_le_div_sq_of_deep hL'_pos hdb.2.2 hscale.nz
      _ ≤ S / L' ^ 2 := div_le_div_of_nonneg_right hsum (sq_nonneg L')
  have hCenergy : C * Weight.energy c n ≤ 1 := by
    calc C * Weight.energy c n
        ≤ C * (S / L' ^ 2) := mul_le_mul_of_nonneg_left henergy hC
      _ = (C * S) / L' ^ 2 := by ring
      _ ≤ 1 := (div_le_one (sq_pos_of_pos hL'_pos)).mpr hCS
  exact ⟨hdb.1, hscale, hdeepL, hCenergy⟩

/-- Upper density `< α` of `DeepBoundedScale c K L₀` at every `Subexponential` non-attracting
parameter whose Nowicki–van Strien partial sums are bounded by `S` (no `Weight.energy` or
`Scale` floor hypothesis). -/
public theorem deepBoundedScale_count_eventually_lt_of_summable {K α S : ℝ}
    (hK : 1024 ≤ K) (hα : 0 < α) (hS : 0 ≤ S) :
    ∃ L₀ : ℝ, 6000 ≤ L₀ ∧
      ∀ {c : ℂ}, c ∈ M → c ∉ attracting → Subexponential c →
        (∀ n : ℕ, ∑ i ∈ Finset.range n, (‖dyn c (i + 1)‖)⁻¹ ≤ S) →
        ∀ᶠ (N : ℕ) in atTop,
          (((Finset.Icc 1 N).filter (fun n ↦ DeepBoundedScale c K L₀ n)).card : ℝ) < α * (N : ℝ) := by
  obtain ⟨L, C, hL, hC, hgood⟩ := goodScale_count_eventually_lt (by linarith : 1 ≤ K) hα
  let L₀ : ℝ := max L (Real.sqrt (C * S) + 1)
  have hLL0 : L ≤ L₀ := le_max_left _ _
  have hCS_le : C * S ≤ L₀ ^ 2 := by
    have hsqrt : Real.sqrt (C * S) ≤ L₀ :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    calc C * S = (Real.sqrt (C * S)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ L₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  refine ⟨L₀, hL.trans hLL0, ?_⟩
  intro c hc hna hsub hsum
  filter_upwards [hgood hc hsub] with N hlt
  have hsub_fin : (Finset.Icc 1 N).filter (fun n ↦ DeepBoundedScale c K L₀ n) ⊆
      (Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, goodScale_of_nonattracting_deep_summable hna hK (by linarith) (by linarith)
      hLL0 hCS_le (hsum n) hn.2⟩
  have hcard :
      (((Finset.Icc 1 N).filter (fun n ↦ DeepBoundedScale c K L₀ n)).card : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_fin
  exact hcard.trans_lt hlt

/-- Fixed-`S` unconditional planar measure zero for `InfiniteReturns` parameters with bounded
Nowicki–van Strien sum and positive upper density of `DeepBoundedScale c K L₀`. -/
public theorem infiniteReturns_summable_bound_deepBoundedScale_null {K α S : ℝ}
    (hK : 1024 ≤ K) (hα : 0 < α) (hS : 0 ≤ S) :
    ∃ L₀ : ℝ, 6000 ≤ L₀ ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧
        (∀ n : ℕ, ∑ i ∈ Finset.range n, (‖dyn c (i + 1)‖)⁻¹ ≤ S) ∧
        ∃ᶠ (N : ℕ) in atTop,
          α * (N : ℝ) ≤
            (((Finset.Icc 1 N).filter (fun n ↦ DeepBoundedScale c K L₀ n)).card : ℝ)} = 0 := by
  obtain ⟨L₀, hL₀, hev⟩ := deepBoundedScale_count_eventually_lt_of_summable hK hα hS
  refine ⟨L₀, hL₀, ?_⟩
  have hae : ∀ᵐ c ∂volume.restrict M, Subexponential c :=
    slow_ae M Subset.rfl M_measurable
  have hzero : volume ({c : ℂ | c ∈ M ∧ ¬ Subexponential c}) = 0 := by
    have h1 : volume.restrict M {c : ℂ | ¬ Subexponential c} = 0 := ae_iff.mp hae
    rwa [Measure.restrict_apply' M_measurable, Set.inter_comm] at h1
  refine measure_mono_null ?_ hzero
  rintro c ⟨hinf, hsum, hfreq⟩
  refine ⟨hinf.exceptional_mem.1, ?_⟩
  intro hsub
  obtain ⟨N, hle, hlt⟩ :=
    (hfreq.and_eventually (hev hinf.exceptional_mem.1 hinf.exceptional_mem.2 hsub hsum)).exists
  exact hlt.not_ge hle

/-- Unconditional planar measure zero for Nowicki–van Strien summable `InfiniteReturns`
parameters that have upper density `≥ α` of `L`-deep bounded-model returns for every `L`.
Requires no `Weight.energy` hypothesis and no `Scale` lower bound. -/
public theorem infiniteReturns_summable_deepBoundedScale_null {K α : ℝ}
    (hK : 1024 ≤ K) (hα : 0 < α) :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      Summable (fun i : ℕ ↦ (‖dyn c (i + 1)‖)⁻¹) ∧
      ∀ L : ℝ, ∃ᶠ (N : ℕ) in atTop,
        α * (N : ℝ) ≤
          (((Finset.Icc 1 N).filter (fun n ↦ DeepBoundedScale c K L n)).card : ℝ)} = 0 := by
  have hnull_nat : ∀ k : ℕ,
      volume {c : ℂ | Renorm.InfiniteReturns c ∧
        (∀ n : ℕ, ∑ i ∈ Finset.range n, (‖dyn c (i + 1)‖)⁻¹ ≤ (k : ℝ)) ∧
        ∀ L : ℝ, ∃ᶠ (N : ℕ) in atTop,
          α * (N : ℝ) ≤
            (((Finset.Icc 1 N).filter (fun n ↦ DeepBoundedScale c K L n)).card : ℝ)} = 0 := by
    intro k
    obtain ⟨L₀, _, hvol⟩ :=
      infiniteReturns_summable_bound_deepBoundedScale_null hK hα (Nat.cast_nonneg k)
    refine measure_mono_null ?_ hvol
    rintro c ⟨hinf, hsum, hall⟩
    exact ⟨hinf, hsum, hall L₀⟩
  have hsub : {c : ℂ | Renorm.InfiniteReturns c ∧
      Summable (fun i : ℕ ↦ (‖dyn c (i + 1)‖)⁻¹) ∧
      ∀ L : ℝ, ∃ᶠ (N : ℕ) in atTop,
        α * (N : ℝ) ≤
          (((Finset.Icc 1 N).filter (fun n ↦ DeepBoundedScale c K L n)).card : ℝ)} ⊆
      ⋃ k : ℕ, {c : ℂ | Renorm.InfiniteReturns c ∧
        (∀ n : ℕ, ∑ i ∈ Finset.range n, (‖dyn c (i + 1)‖)⁻¹ ≤ (k : ℝ)) ∧
        ∀ L : ℝ, ∃ᶠ (N : ℕ) in atTop,
          α * (N : ℝ) ≤
            (((Finset.Icc 1 N).filter (fun n ↦ DeepBoundedScale c K L n)).card : ℝ)} := by
    rintro c ⟨hinf, hsumm, hall⟩
    refine Set.mem_iUnion.mpr ⟨⌈∑' i : ℕ, (‖dyn c (i + 1)‖)⁻¹⌉₊, hinf, ?_, hall⟩
    intro n
    exact (hsumm.sum_le_tsum (Finset.range n) (fun i _ ↦ by positivity)).trans (Nat.le_ceil _)
  exact measure_mono_null hsub (measure_iUnion_null hnull_nat)

end
end MandelbrotArea.Periods
