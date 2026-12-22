module

public import MandelbrotArea.QuadRatioControl
public import MandelbrotArea.PrecriticalLandingsBridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero Upper Density and Measure-Zero Criteria for Deep Low-Energy QuadTransfer Scales

This module bridges the QuadTransfer relative-dominance theory (QuadPrefixDominance,
QuadRatioControl, QuadCutPointwise, QuadBandEnergy) with Density.Subexponential
and planar measure zero of InfiniteReturns parameters:

1. Exact logarithmic-derivative and exponential growth structure
   (dyn_zero, model_zero, model_succ, rate_zero, norm_dyn_le_four_pow,
    critical_lower_of_scale, stretch_zero_le_linear_of_scale,
    rate_eq_sum_velocity, norm_rate_upper_of_subexponential):
   for every c ∈ M with Subexponential c and every K ≥ 1, b > 4,
   eventually every n satisfying Scale c n ‖critical n c‖ K and Contacts.Deep c n 1
   obeys ‖rate c n‖ ≤ b ^ n, while stretch c n 0 ≤ log (2 * K) + n * log 4.
2. Telescoping AM-GM chain lower bound
   (prod_le_mean_pow, rate_chain_lower_bound, deriv_model_chain_lower_bound):
   along any chain 0 = i_0 < i_1 < ... < i_m of deep low-energy Scale times,
   iterating QuadPrefixDominance.earlier and applying AM-GM to the telescoping sum
   of stretch increments yields
   (1 / ‖c‖) * (m / (ε * stretch c i_m 0)) ^ m ≤ ‖rate c i_m‖.
3. Unconditional zero upper density and planar measure zero
   (goodScale_count_eventually_lt, ae_goodScale_count_eventually_lt,
    infiniteReturns_positive_goodScale_density_null, goodScale_velocity_stability):
   for every K ≥ 1 and α > 0, there exist explicit L ≥ 6000 and C ≥ 1
   (independent of c) such that at every c ∈ M with Subexponential c
   (hence Lebesgue-a.e. c ∈ M), the good-scale set
   {n > 0 | Scale c n ‖critical n c‖ K ∧ Contacts.Deep c n L ∧ C * Weight.energy c n ≤ 1}
   has upper natural density < α. Consequently, the locus of InfiniteReturns
   parameters with upper density ≥ α of such scales has planar Lebesgue measure zero.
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

/-- A positive time n is a (K, L, C)-good QuadTransfer scale at c when the rescaled
critical value is bounded above and below by K, the critical return is L-deep, and the
quadratic band energy satisfies C * Weight.energy c n ≤ 1. -/
@[expose] public def GoodScale (c : ℂ) (K L C : ℝ) (n : ℕ) : Prop :=
  0 < n ∧
  Scale c n ‖critical n c‖ K ∧
  Contacts.Deep c n L ∧
  C * Weight.energy c n ≤ 1

/-! ### 1. Exact logarithmic-derivative structure and subexponential upper bound -/

public lemma dyn_zero (c : ℂ) : dyn c 0 = 1 := rfl

public lemma model_zero (c : ℂ) : model 0 c = c := by
  simp [model, dyn_zero, critical]

public lemma model_succ (n : ℕ) (c : ℂ) :
    model (n + 1) c = 2 * model n c * critical (n + 1) c := by
  simp only [model, dyn_succ]
  ring

public lemma rate_zero (c : ℂ) : rate c 0 = c⁻¹ := by
  have hfn : model 0 = id := funext model_zero
  rw [rate, hfn, deriv_id', id_eq, one_div]

public lemma norm_dyn_le_four_pow {c : ℂ} (hc : c ∈ M) (n : ℕ) :
    ‖dyn c n‖ ≤ 4 ^ n := by
  induction n with
  | zero => simp [dyn_zero]
  | succ n ih =>
    rw [dyn_succ, norm_mul, norm_mul, Complex.norm_two, pow_succ']
    have hcrit : ‖critical n c‖ ≤ 2 := critical_bound hc n
    calc 2 * ‖critical n c‖ * ‖dyn c n‖
        ≤ (2 * 2) * 4 ^ n := by
          gcongr
      _ = 4 * 4 ^ n := by norm_num

public lemma critical_lower_of_scale {c : ℂ} (hc : c ∈ M) {n : ℕ} {K : ℝ}
    (hs : Scale c n ‖critical n c‖ K) :
    1 ≤ K * 4 ^ n * ‖critical n c‖ := by
  have hK : 0 ≤ K := hs.pos.le
  have hdyn : ‖dyn c n‖ ≤ 4 ^ n := norm_dyn_le_four_pow hc n
  calc (1 : ℝ) ≤ K * ‖model n c‖ := hs.lower
    _ = K * (‖dyn c n‖ * ‖critical n c‖) := by rw [model, norm_mul]
    _ ≤ K * (4 ^ n * ‖critical n c‖) := by gcongr
    _ = K * 4 ^ n * ‖critical n c‖ := by ring

public lemma stretch_zero_le_linear_of_scale {c : ℂ} (hc : c ∈ M) {n : ℕ} {K : ℝ}
    (hs : Scale c n ‖critical n c‖ K) :
    stretch c n 0 ≤ Real.log (2 * K) + (n : ℝ) * Real.log 4 := by
  have hcrit_pos : 0 < ‖critical n c‖ := norm_pos_iff.mpr hs.nz
  have hKpos : 0 < K := hs.pos
  have hc2 : ‖critical 0 c‖ ≤ 2 := critical_bound hc 0
  have hlow : 1 ≤ K * 4 ^ n * ‖critical n c‖ := critical_lower_of_scale hc hs
  have hratio : ‖critical 0 c‖ / ‖critical n c‖ ≤ (2 * K) * (4 : ℝ) ^ n := by
    rw [div_le_iff₀ hcrit_pos]
    calc ‖critical 0 c‖ ≤ 2 * 1 := by linarith
      _ ≤ 2 * (K * 4 ^ n * ‖critical n c‖) := by gcongr
      _ = (2 * K) * (4 : ℝ) ^ n * ‖critical n c‖ := by ring
  by_cases hc0 : ‖critical 0 c‖ = 0
  · rw [stretch, hc0, zero_div, Real.log_zero]
    have h1 : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith [hs.one])
    have h2 : 0 ≤ (n : ℝ) * Real.log 4 :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by norm_num))
    linarith
  · have hpos : 0 < ‖critical 0 c‖ / ‖critical n c‖ :=
      div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc0)) hcrit_pos
    calc stretch c n 0 = Real.log (‖critical 0 c‖ / ‖critical n c‖) := rfl
      _ ≤ Real.log ((2 * K) * (4 : ℝ) ^ n) := Real.log_le_log hpos hratio
      _ = Real.log (2 * K) + Real.log ((4 : ℝ) ^ n) :=
          Real.log_mul (by positivity) (by positivity)
      _ = Real.log (2 * K) + (n : ℝ) * Real.log 4 := by rw [Real.log_pow]

public lemma rate_eq_sum_velocity {c : ℂ} {n : ℕ} (h : ∀ j ≤ n, critical j c ≠ 0) :
    rate c n = ∑ j ∈ Finset.range (n + 1), velocity c j := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, rate_zero, velocity]
    have h0 : critical 0 = id := rfl
    rw [h0, deriv_id', id_eq, one_div]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih (fun j hj ↦ h j (hj.trans (Nat.le_succ n)))]
    have hfn : model (n + 1) = fun z ↦ (2 * model n z) * critical (n + 1) z :=
      funext (model_succ n)
    have hd1 : HasDerivAt (fun z ↦ 2 * model n z) (2 * deriv (model n) c) c :=
      ((model_analytic n c).differentiableAt.hasDerivAt).const_mul 2
    have hd2 : HasDerivAt (critical (n + 1)) (deriv (critical (n + 1)) c) c :=
      (critical_entire (n + 1) c).hasDerivAt
    have hprod : deriv (model (n + 1)) c =
        (2 * deriv (model n) c) * critical (n + 1) c +
          (2 * model n c) * deriv (critical (n + 1)) c := by
      rw [hfn]
      exact (hd1.mul hd2).deriv
    have hdyn_ne : dyn c n ≠ 0 := by
      clear ih hfn hd1 hd2 hprod
      induction n with
      | zero => simp [dyn_zero]
      | succ k ihk =>
        rw [dyn_succ]
        exact mul_ne_zero (mul_ne_zero two_ne_zero (h k (by omega)))
          (ihk (fun j hj ↦ h j (by omega)))
    have hm_ne : model n c ≠ 0 := by
      rw [model]
      exact mul_ne_zero hdyn_ne (h n (Nat.le_succ n))
    have hc_ne : critical (n + 1) c ≠ 0 := h (n + 1) le_rfl
    rw [rate, hprod, model_succ, rate, velocity]
    field_simp [hm_ne, hc_ne]

public theorem norm_rate_upper_of_subexponential {c : ℂ} (hc : c ∈ M)
    (hsub : Subexponential c) {K : ℝ} (hK : 1 ≤ K) {b : ℝ} (hb : 4 < b) :
    ∀ᶠ n in atTop, Scale c n ‖critical n c‖ K → Contacts.Deep c n 1 →
      ‖rate c n‖ ≤ b ^ n := by
  let r : ℝ := (1 + b / 4) / 2
  have hr1 : 1 < r := by dsimp [r]; linarith
  have h4r_lt : 4 * r < b := by dsimp [r]; linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hb_pos : 0 < b := by linarith
  have hlim := hsub 1 r hr1
  simp only [iteratedDeriv_one] at hlim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually_lt_const zero_lt_one)
  let M₀ : ℝ := max 1 ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩
    fun j ↦ ‖deriv (critical j) c‖ / r ^ j)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hderiv_le : ∀ j : ℕ, ‖deriv (critical j) c‖ ≤ M₀ * r ^ j := by
    intro j
    by_cases hj : j < N₀
    · have hmem : j ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
      have hle : ‖deriv (critical j) c‖ / r ^ j ≤ M₀ :=
        le_trans (Finset.le_sup' (f := fun j ↦ ‖deriv (critical j) c‖ / r ^ j) hmem)
          (le_max_right _ _)
      exact (div_le_iff₀ (pow_pos hr_pos j)).mp hle
    · have hlt : ‖deriv (critical j) c‖ / r ^ j < 1 := hN₀ j (by omega)
      have hle : ‖deriv (critical j) c‖ / r ^ j ≤ M₀ :=
        hlt.le.trans (le_max_left _ _)
      exact (div_le_iff₀ (pow_pos hr_pos j)).mp hle
  let C₀ : ℝ := M₀ * K * (r / (r - 1))
  have hC₀_pos : 0 < C₀ := by
    have : 0 < r - 1 := sub_pos.mpr hr1
    have : 0 < K := zero_lt_one.trans_le hK
    positivity
  have hratio_lt : (4 * r) / b < 1 := (div_lt_one hb_pos).mpr h4r_lt
  have htend : Tendsto (fun n : ℕ ↦ C₀ * ((4 * r) / b) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt).const_mul C₀
  filter_upwards [htend.eventually_lt_const zero_lt_one] with n hn hs hdeep
  have hcrit_pos : 0 < ‖critical n c‖ := norm_pos_iff.mpr hs.nz
  have hcrit_ge : ∀ j ≤ n, ‖critical n c‖ ≤ ‖critical j c‖ := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_rfl
    · simpa using hdeep j hlt
  have hcrit_ne : ∀ j ≤ n, critical j c ≠ 0 := fun j hj ↦
    norm_pos_iff.mp (hcrit_pos.trans_le (hcrit_ge j hj))
  have hlow : 1 ≤ K * 4 ^ n * ‖critical n c‖ := critical_lower_of_scale hc hs
  have hinv_le : (‖critical n c‖)⁻¹ ≤ K * 4 ^ n := by
    rw [inv_le_iff_one_le_mul₀' hcrit_pos]
    linarith
  have hsum_geom : ∑ j ∈ Finset.range (n + 1), r ^ j ≤ (r / (r - 1)) * r ^ n := by
    rw [geom_sum_eq (ne_of_gt hr1)]
    have hrsub : 0 < r - 1 := sub_pos.mpr hr1
    rw [div_le_iff₀ hrsub]
    have : (r / (r - 1)) * r ^ n * (r - 1) = r ^ (n + 1) := by
      rw [pow_succ']
      field_simp [ne_of_gt hrsub]
    rw [this]
    linarith
  have hrate_le : ‖rate c n‖ ≤ C₀ * (4 * r) ^ n := by
    rw [rate_eq_sum_velocity hcrit_ne]
    calc ‖∑ j ∈ Finset.range (n + 1), velocity c j‖
        ≤ ∑ j ∈ Finset.range (n + 1), ‖velocity c j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), (M₀ * K * 4 ^ n) * r ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [velocity, norm_div]
          calc ‖deriv (critical j) c‖ / ‖critical j c‖
              ≤ (M₀ * r ^ j) / ‖critical n c‖ := by
                gcongr
                · exact hderiv_le j
                · exact hcrit_ge j hjle
            _ = M₀ * r ^ j * (‖critical n c‖)⁻¹ := by rw [div_eq_mul_inv]
            _ ≤ M₀ * r ^ j * (K * 4 ^ n) := by gcongr
            _ = (M₀ * K * 4 ^ n) * r ^ j := by ring
      _ = (M₀ * K * 4 ^ n) * ∑ j ∈ Finset.range (n + 1), r ^ j := by
          rw [← Finset.mul_sum]
      _ ≤ (M₀ * K * 4 ^ n) * ((r / (r - 1)) * r ^ n) := by
          gcongr
      _ = C₀ * (4 * r) ^ n := by
          dsimp [C₀]
          rw [mul_pow]
          ring
  have hstep : C₀ * (4 * r) ^ n ≤ b ^ n := by
    have h1 : C₀ * ((4 * r) / b) ^ n ≤ 1 := hn.le
    rw [div_pow] at h1
    have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hb_pos.le n)
    rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt (pow_pos hb_pos n)), one_mul] at this
    exact this
  exact hrate_le.trans hstep

/-! ### 2. Elementary AM-GM and telescoping chain lower bound on ‖rate c n‖ -/

/-- Elementary AM-GM inequality on Fin m: the product of m nonnegative reals is at most
the m-th power of their arithmetic mean. -/
public lemma prod_le_mean_pow {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∏ j : Fin m, x j ≤ ((∑ j : Fin m, x j) / (m : ℝ)) ^ m := by
  set s : ℝ := ∑ j : Fin m, x j
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ hx j
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hzero : ∀ j : Fin m, x j = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hx j)).mp hs0.symm
      intro j
      exact this j (Finset.mem_univ j)
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) (hzero ⟨0, hm⟩)]
    positivity
  · set μ : ℝ := s / (m : ℝ)
    have hμ_pos : 0 < μ := div_pos hs_pos (Nat.cast_pos.mpr hm)
    have hratio : ∏ j : Fin m, (x j / μ) ≤ 1 := by
      calc ∏ j : Fin m, (x j / μ)
          ≤ ∏ j : Fin m, Real.exp (x j / μ - 1) := by
            gcongr with j _
            · exact fun j _ ↦ div_nonneg (hx j) hμ_pos.le
            · linarith [Real.add_one_le_exp (x j / μ - 1)]
        _ = Real.exp (∑ j : Fin m, (x j / μ - 1)) := by rw [Real.exp_sum]
        _ = Real.exp 0 := by
            congr 1
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
            dsimp [μ]
            have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
            field_simp [ne_of_gt hs_pos, hm_ne]
            ring
        _ = 1 := Real.exp_zero
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      div_le_one (pow_pos hμ_pos m)] at hratio
    exact hratio

/-- Iterating QuadPrefixDominance.earlier along any strictly increasing chain of good scales
and applying AM-GM to the telescoping sum of stretch increments yields an explicit
lower bound on ‖rate c (i (Fin.last m))‖. -/
public theorem rate_chain_lower_bound {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
      ∀ {c : ℂ} {m : ℕ} (i : Fin (m + 1) → ℕ),
        ‖c‖ ≤ 2 → c ≠ 0 → 0 < m →
        StrictMono i → i 0 = 0 →
        (∀ j : Fin m, GoodScale c K L C (i j.succ)) →
        (1 / ‖c‖) * ((m : ℝ) / (ε * stretch c (i (Fin.last m)) 0)) ^ m ≤
          ‖rate c (i (Fin.last m))‖ := by
  obtain ⟨L, C, hL, hC, hdom⟩ := earlier hK hε
  refine ⟨L, C, hL, hC, ?_⟩
  intro c m i hc2 hc0 hm hmono hi0 hgood
  have hstep : ∀ j : Fin m,
      ‖rate c (i j.castSucc)‖ ≤
        ε * stretch c (i j.succ) (i j.castSucc) * ‖rate c (i j.succ)‖ := by
    intro j
    have hg := hgood j
    exact hdom hc2 hg.2.1 (hmono j.castSucc_lt_succ) hg.2.2.1 hg.2.2.2
  have hstretch_pos : ∀ j : Fin m, 0 < stretch c (i j.succ) (i j.castSucc) := by
    intro j
    have hg := hgood j
    have hcrit_pos : 0 < ‖critical (i j.succ) c‖ := norm_pos_iff.mpr hg.2.1.nz
    have hdeep_j : L * ‖critical (i j.succ) c‖ ≤ ‖critical (i j.castSucc) c‖ :=
      hg.2.2.1 (i j.castSucc) (hmono j.castSucc_lt_succ)
    have hgt1 : 1 < ‖critical (i j.castSucc) c‖ / ‖critical (i j.succ) c‖ := by
      rw [one_lt_div hcrit_pos]
      have : (1 : ℝ) < L := by linarith
      nlinarith
    exact Real.log_pos hgt1
  have hcrit_ne_all : ∀ k : Fin (m + 1), critical (i k) c ≠ 0 := by
    intro k
    refine Fin.cases ?_ ?_ k
    · simpa [hi0, critical] using hc0
    · intro j
      exact (hgood j).2.1.nz
  have hprod_rate :
      ‖rate c (i 0)‖ ≤
        (∏ j : Fin m, (ε * stretch c (i j.succ) (i j.castSucc))) *
          ‖rate c (i (Fin.last m))‖ := by
    have hpos_fac : ∀ j : Fin m, 0 ≤ ε * stretch c (i j.succ) (i j.castSucc) := fun j ↦
      mul_nonneg hε.le (hstretch_pos j).le
    clear hstretch_pos hcrit_ne_all hc2 hc0 hm hmono hi0 hgood hdom
    induction m with
    | zero =>
      simp
    | succ m ih =>
      have htail := ih (fun k : Fin (m + 1) ↦ i k.castSucc)
        (fun j ↦ hstep j.castSucc) (fun j ↦ hpos_fac j.castSucc)
      rw [Fin.prod_univ_castSucc]
      have hlast := hstep (Fin.last m)
      have hnn : 0 ≤ ∏ j : Fin m, (ε * stretch c (i j.castSucc.succ) (i j.castSucc.castSucc)) :=
        Finset.prod_nonneg fun j _ ↦ hpos_fac j.castSucc
      calc ‖rate c (i 0)‖
          ≤ (∏ j : Fin m, (ε * stretch c (i j.castSucc.succ) (i j.castSucc.castSucc))) *
              ‖rate c (i (Fin.last m).castSucc)‖ := htail
        _ ≤ (∏ j : Fin m, (ε * stretch c (i j.castSucc.succ) (i j.castSucc.castSucc))) *
              (ε * stretch c (i (Fin.last m).succ) (i (Fin.last m).castSucc) *
                ‖rate c (i (Fin.last m).succ)‖) :=
            mul_le_mul_of_nonneg_left hlast hnn
        _ = ((∏ j : Fin m, (ε * stretch c (i j.castSucc.succ) (i j.castSucc.castSucc))) *
              (ε * stretch c (i (Fin.last m).succ) (i (Fin.last m).castSucc))) *
                ‖rate c (i (Fin.last (m + 1)))‖ := by
            simp only [Fin.succ_last]
            ring
  have hsum_stretch :
      ∑ j : Fin m, stretch c (i j.succ) (i j.castSucc) = stretch c (i (Fin.last m)) 0 := by
    have hlog_sub : ∀ j : Fin m,
        stretch c (i j.succ) (i j.castSucc) =
          Real.log ‖critical (i j.castSucc) c‖ - Real.log ‖critical (i j.succ) c‖ := by
      intro j
      rw [stretch, Real.log_div (norm_ne_zero_iff.mpr (hcrit_ne_all j.castSucc))
        (norm_ne_zero_iff.mpr (hcrit_ne_all j.succ))]
    simp_rw [hlog_sub]
    have htele : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ),
        ∑ j : Fin m, (f j.castSucc - f j.succ) = f 0 - f (Fin.last m) := by
      intro k f
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.succ_castSucc, Fin.succ_last]
        rw [ih (fun r ↦ f r.castSucc), Fin.castSucc_zero]
        ring
    have htele' := htele (fun k : Fin (m + 1) ↦ Real.log ‖critical (i k) c‖)
    rw [htele', hi0, ← Real.log_div (norm_ne_zero_iff.mpr (by simpa [critical] using hc0))
      (norm_ne_zero_iff.mpr (hcrit_ne_all (Fin.last m))), stretch]
  have hS_pos : 0 < stretch c (i (Fin.last m)) 0 := by
    rw [← hsum_stretch]
    exact Finset.sum_pos (fun j _ ↦ hstretch_pos j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hamgm :
      ∏ j : Fin m, stretch c (i j.succ) (i j.castSucc) ≤
        (stretch c (i (Fin.last m)) 0 / (m : ℝ)) ^ m := by
    rw [← hsum_stretch]
    exact prod_le_mean_pow hm _ (fun j ↦ (hstretch_pos j).le)
  have hprod_le :
      ∏ j : Fin m, (ε * stretch c (i j.succ) (i j.castSucc)) ≤
        (ε * stretch c (i (Fin.last m)) 0 / (m : ℝ)) ^ m := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_div_assoc, mul_pow]
    exact mul_le_mul_of_nonneg_left hamgm (pow_nonneg hε.le m)
  have hrate0 : ‖rate c (i 0)‖ = 1 / ‖c‖ := by
    rw [hi0, rate_zero, norm_inv, one_div]
  have hden_pos : 0 < (ε * stretch c (i (Fin.last m)) 0 / (m : ℝ)) ^ m := by
    have : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    positivity
  have hcomb :
      1 / ‖c‖ ≤ (ε * stretch c (i (Fin.last m)) 0 / (m : ℝ)) ^ m *
        ‖rate c (i (Fin.last m))‖ := by
    rw [← hrate0]
    exact hprod_rate.trans (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _))
  have hinv_eq :
      ((m : ℝ) / (ε * stretch c (i (Fin.last m)) 0)) ^ m =
        ((ε * stretch c (i (Fin.last m)) 0 / (m : ℝ)) ^ m)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hinv_eq, mul_comm, ← div_eq_inv_mul, div_le_iff₀ hden_pos]
  linarith

/-- Derivative-level corollary: lower bound on ‖deriv (model (i (Fin.last m))) c‖. -/
public theorem deriv_model_chain_lower_bound {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
      ∀ {c : ℂ} {m : ℕ} (i : Fin (m + 1) → ℕ),
        ‖c‖ ≤ 2 → c ≠ 0 → 0 < m →
        StrictMono i → i 0 = 0 →
        (∀ j : Fin m, GoodScale c K L C (i j.succ)) →
        (1 / (K * ‖c‖)) * ((m : ℝ) / (ε * stretch c (i (Fin.last m)) 0)) ^ m ≤
          ‖deriv (model (i (Fin.last m))) c‖ := by
  obtain ⟨L, C, hL, hC, hchain⟩ := rate_chain_lower_bound hK hε
  refine ⟨L, C, hL, hC, ?_⟩
  intro c m i hc2 hc0 hm hmono hi0 hgood
  have hrate := hchain i hc2 hc0 hm hmono hi0 hgood
  have hs : Scale c (i (Fin.last m)) ‖critical (i (Fin.last m)) c‖ K := by
    have hlast_eq : Fin.last m = (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).succ := by
      ext
      simp [Fin.last]
      omega
    rw [hlast_eq]
    exact (hgood ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).2.1
  have hm_pos : 0 < ‖model (i (Fin.last m)) c‖ := by
    have := hs.lower
    have hKpos : 0 < K := hs.pos
    nlinarith
  have hrate_eq : ‖deriv (model (i (Fin.last m))) c‖ =
      ‖rate c (i (Fin.last m))‖ * ‖model (i (Fin.last m)) c‖ := by
    rw [rate, norm_div, div_mul_cancel₀ _ (ne_of_gt hm_pos)]
  rw [hrate_eq]
  have hKpos : 0 < K := hs.pos
  have hminv : K⁻¹ ≤ ‖model (i (Fin.last m)) c‖ := by
    rw [inv_le_iff_one_le_mul₀' hKpos]
    exact hs.lower
  calc (1 / (K * ‖c‖)) * ((m : ℝ) / (ε * stretch c (i (Fin.last m)) 0)) ^ m
      = ((1 / ‖c‖) * ((m : ℝ) / (ε * stretch c (i (Fin.last m)) 0)) ^ m) * K⁻¹ := by
        field_simp [ne_of_gt hKpos, norm_ne_zero_iff.mpr hc0]
    _ ≤ ‖rate c (i (Fin.last m))‖ * ‖model (i (Fin.last m)) c‖ := by
        gcongr

/-! ### 3. Unconditional zero upper density and planar measure zero -/

/-- For every K ≥ 1 and α > 0, there exist L ≥ 6000 and C ≥ 1 (independent of c)
such that at every c ∈ M with Subexponential c, the set of (K, L, C)-good scales has
upper natural density strictly less than α. -/
public theorem goodScale_count_eventually_lt {K α : ℝ} (hK : 1 ≤ K) (hα : 0 < α) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
      ∀ {c : ℂ}, c ∈ M → Subexponential c →
        ∀ᶠ (N : ℕ) in atTop,
          (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ) < α * (N : ℝ) := by
  let q : ℕ := ⌈1 / α⌉₊ + 1
  have hq_pos : 0 < q := Nat.succ_pos _
  have hq_ge : 1 / α ≤ (q : ℝ) := by
    exact (Nat.le_ceil (1 / α)).trans (by exact_mod_cast Nat.le_succ _)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let ε : ℝ := α / (2 * Real.log 4 * (6 : ℝ) ^ q)
  have hε : 0 < ε := by positivity
  obtain ⟨L, C, hL, hC, hchain⟩ := rate_chain_lower_bound hK hε
  refine ⟨L, C, hL, hC, ?_⟩
  intro c hc hsub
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
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (norm_rate_upper_of_subexponential hc hsub hK (by norm_num : (4 : ℝ) < 5))
  let N₂ : ℕ := max (max N₁ 4) (⌈Real.log (2 * K) / Real.log 4⌉₊ + 1)
  refine eventually_atTop.mpr ⟨⌈(N₂ : ℝ) / α⌉₊ + 1, fun N hN ↦ ?_⟩
  by_contra hge
  push Not at hge
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)
  set m : ℕ := S.card
  have hm_real : α * (N : ℝ) ≤ (m : ℝ) := hge
  have hN_ge_N2_div : (N₂ : ℝ) / α ≤ (N : ℝ) := by
    have : (⌈(N₂ : ℝ) / α⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_succ_le hN))
    exact (Nat.le_ceil _).trans this
  have hN2_le_m : (N₂ : ℝ) ≤ (m : ℝ) := by
    have h1 : (N₂ : ℝ) ≤ α * (N : ℝ) := by
      have := (div_le_iff₀ hα).mp hN_ge_N2_div
      linarith
    exact h1.trans hm_real
  have hN2_le_m_nat : N₂ ≤ m := by exact_mod_cast hN2_le_m
  have hm_pos : 0 < m := by
    have : 4 ≤ N₂ := le_trans (le_max_right N₁ 4) (le_max_left _ _)
    omega
  let emb : Fin m ↪o ℕ := S.orderEmbOfFin rfl
  let i : Fin (m + 1) → ℕ := Fin.cases 0 (fun j ↦ emb j)
  have hi0 : i 0 = 0 := rfl
  have hi_succ : ∀ j : Fin m, i j.succ = emb j := fun j ↦ rfl
  have hi_mem : ∀ j : Fin m, emb j ∈ S := fun j ↦ S.orderEmbOfFin_mem rfl j
  have hi_pos : ∀ j : Fin m, 0 < emb j := fun j ↦
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp (Finset.mem_filter.mp (hi_mem j)).1).1
  have hi_le_N : ∀ j : Fin m, emb j ≤ N := fun j ↦
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (hi_mem j)).1).2
  have hgood_i : ∀ j : Fin m, GoodScale c K L C (i j.succ) := fun j ↦
    (Finset.mem_filter.mp (hi_mem j)).2
  have hmono : StrictMono i := by
    intro a b
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => intro h; exact (lt_irrefl _ h).elim
      | succ j => intro _; exact hi_pos j
    | succ j₁ =>
      induction b using Fin.cases with
      | zero => intro h; exact (Fin.not_lt_zero _ h).elim
      | succ j₂ => intro h; exact emb.strictMono (Fin.succ_lt_succ_iff.mp h)
  let j_last : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
  have hlast_eq : Fin.last m = j_last.succ := by
    ext
    simp [Fin.last, j_last]
    omega
  have him_good : GoodScale c K L C (i (Fin.last m)) := by
    rw [hlast_eq]
    exact hgood_i j_last
  have him_le_N : i (Fin.last m) ≤ N := by
    rw [hlast_eq, hi_succ]
    exact hi_le_N j_last
  have hm_le_im : m ≤ i (Fin.last m) := by
    have hstep_le : ∀ k : Fin (m + 1), (k : ℕ) ≤ i k := by
      intro k
      induction k using Fin.induction with
      | zero => simp [hi0]
      | succ k ih =>
        have hlt : i k.castSucc < i k.succ := hmono k.castSucc_lt_succ
        simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
        omega
    simpa [Fin.last] using hstep_le (Fin.last m)
  have him_ge_N1 : N₁ ≤ i (Fin.last m) :=
    le_trans (le_trans (le_max_left N₁ 4) (le_max_left _ _)) (hN2_le_m_nat.trans hm_le_im)
  have him_ge_4 : 4 ≤ i (Fin.last m) :=
    le_trans (le_trans (le_max_right N₁ 4) (le_max_left _ _)) (hN2_le_m_nat.trans hm_le_im)
  have hN_le_qm : N ≤ q * m := by
    have hN_real : (N : ℝ) ≤ (q : ℝ) * (m : ℝ) := by
      calc (N : ℝ) = (1 / α) * (α * (N : ℝ)) := by field_simp [ne_of_gt hα]
        _ ≤ (q : ℝ) * (m : ℝ) := by gcongr
    exact_mod_cast hN_real
  have him_le_qm : i (Fin.last m) ≤ q * m := him_le_N.trans hN_le_qm
  have hlog2K_le : Real.log (2 * K) ≤ (N : ℝ) * Real.log 4 := by
    have hN_ge_N2 : N₂ ≤ N := hN2_le_m_nat.trans (hm_le_im.trans him_le_N)
    have hceil_le : (⌈Real.log (2 * K) / Real.log 4⌉₊ : ℝ) ≤ (N : ℝ) := by
      have h1 : ⌈Real.log (2 * K) / Real.log 4⌉₊ ≤ N₂ :=
        le_trans (Nat.le_succ _) (le_max_right _ _)
      exact_mod_cast h1.trans hN_ge_N2
    exact (div_le_iff₀ hlog4_pos).mp ((Nat.le_ceil _).trans hceil_le)
  have hstretch_le : stretch c (i (Fin.last m)) 0 ≤ 2 * (N : ℝ) * Real.log 4 := by
    have h1 := stretch_zero_le_linear_of_scale hc him_good.2.1
    have h2 : (i (Fin.last m) : ℝ) * Real.log 4 ≤ (N : ℝ) * Real.log 4 := by
      gcongr
    linarith
  have hstretch_pos : 0 < stretch c (i (Fin.last m)) 0 := by
    have hcrit_pos : 0 < ‖critical (i (Fin.last m)) c‖ := norm_pos_iff.mpr him_good.2.1.nz
    have hdeep0 : L * ‖critical (i (Fin.last m)) c‖ ≤ ‖critical 0 c‖ :=
      him_good.2.2.1 0 him_good.1
    have hgt1 : 1 < ‖critical 0 c‖ / ‖critical (i (Fin.last m)) c‖ := by
      rw [one_lt_div hcrit_pos]
      have : (1 : ℝ) < L := by linarith
      nlinarith
    exact Real.log_pos hgt1
  have hbase_ge : (6 : ℝ) ^ q ≤ (m : ℝ) / (ε * stretch c (i (Fin.last m)) 0) := by
    rw [le_div_iff₀ (mul_pos hε hstretch_pos)]
    calc (6 : ℝ) ^ q * (ε * stretch c (i (Fin.last m)) 0)
        ≤ (6 : ℝ) ^ q * (ε * (2 * (N : ℝ) * Real.log 4)) := by gcongr
      _ = α * (N : ℝ) := by
          dsimp [ε]
          field_simp [ne_of_gt hlog4_pos]
      _ ≤ (m : ℝ) := hm_real
  have hlow_rate : (1 / 2 : ℝ) * (6 : ℝ) ^ (i (Fin.last m)) ≤ ‖rate c (i (Fin.last m))‖ := by
    have hch := hchain i hc2 hc0 hm_pos hmono hi0 hgood_i
    have hhalf : (1 / 2 : ℝ) ≤ 1 / ‖c‖ :=
      one_div_le_one_div_of_le (norm_pos_iff.mpr hc0) hc2
    have hpow1 : (6 : ℝ) ^ (i (Fin.last m)) ≤ ((6 : ℝ) ^ q) ^ m := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) him_le_qm
    have hpow2 : ((6 : ℝ) ^ q) ^ m ≤ ((m : ℝ) / (ε * stretch c (i (Fin.last m)) 0)) ^ m :=
      pow_le_pow_left₀ (by positivity) hbase_ge m
    calc (1 / 2 : ℝ) * (6 : ℝ) ^ (i (Fin.last m))
        ≤ (1 / ‖c‖) * ((m : ℝ) / (ε * stretch c (i (Fin.last m)) 0)) ^ m := by
          gcongr
          exact hpow1.trans hpow2
      _ ≤ ‖rate c (i (Fin.last m))‖ := hch
  have hdeep1 : Contacts.Deep c (i (Fin.last m)) 1 := fun k hk ↦ by
    have h1 := him_good.2.2.1 k hk
    have : 1 * ‖critical (i (Fin.last m)) c‖ ≤ L * ‖critical (i (Fin.last m)) c‖ := by
      gcongr
      linarith
    exact this.trans h1
  have hup_rate : ‖rate c (i (Fin.last m))‖ ≤ (5 : ℝ) ^ (i (Fin.last m)) :=
    hN₁ (i (Fin.last m)) him_ge_N1 him_good.2.1 hdeep1
  have hcontra : (1 / 2 : ℝ) * (6 : ℝ) ^ (i (Fin.last m)) ≤ (5 : ℝ) ^ (i (Fin.last m)) :=
    hlow_rate.trans hup_rate
  have h65 : (2 : ℝ) < (6 / 5 : ℝ) ^ (i (Fin.last m)) := by
    calc (2 : ℝ) < (6 / 5 : ℝ) ^ 4 := by norm_num
      _ ≤ (6 / 5 : ℝ) ^ (i (Fin.last m)) := pow_le_pow_right₀ (by norm_num) him_ge_4
  rw [div_pow, lt_div_iff₀ (by positivity)] at h65
  linarith

/-- Lebesgue-a.e. c ∈ M has upper natural density < α of (K, L, C)-good scales. -/
public theorem ae_goodScale_count_eventually_lt {K α : ℝ} (hK : 1 ≤ K) (hα : 0 < α) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
      ∀ᵐ c ∂volume.restrict M,
        ∀ᶠ (N : ℕ) in atTop,
          (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ) < α * (N : ℝ) := by
  obtain ⟨L, C, hL, hC, hgood⟩ := goodScale_count_eventually_lt hK hα
  refine ⟨L, C, hL, hC, ?_⟩
  filter_upwards [ae_restrict_mem M_measurable, slow_ae M Subset.rfl M_measurable]
    with c hc hsub
  exact hgood hc hsub

/-- Unconditional planar measure zero of InfiniteReturns parameters with positive upper
natural density ≥ α of (K, L, C)-good QuadTransfer scales. -/
public theorem infiniteReturns_positive_goodScale_density_null {K α : ℝ}
    (hK : 1 ≤ K) (hα : 0 < α) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧
        ∃ᶠ (N : ℕ) in atTop,
          α * (N : ℝ) ≤
            (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ)} = 0 := by
  obtain ⟨L, C, hL, hC, hae⟩ := ae_goodScale_count_eventually_lt hK hα
  refine ⟨L, C, hL, hC, ?_⟩
  have hzero : volume ({c : ℂ | c ∈ M ∧
      ¬ (∀ᶠ (N : ℕ) in atTop,
        (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ) <
          α * (N : ℝ))}) = 0 := by
    have h1 : volume.restrict M {c : ℂ |
        ¬ (∀ᶠ (N : ℕ) in atTop,
          (((Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)).card : ℝ) <
            α * (N : ℝ))} = 0 := ae_iff.mp hae
    rwa [Measure.restrict_apply' M_measurable, Set.inter_comm] at h1
  refine measure_mono_null ?_ hzero
  rintro c ⟨hinf, hfreq⟩
  refine ⟨hinf.exceptional_mem.1, ?_⟩
  intro hev
  obtain ⟨N, hle, hlt⟩ := (hfreq.and_eventually hev).exists
  exact hlt.not_ge hle

/-- Velocity-ratio stability along good scales at every Subexponential parameter:
combining QuadRatioControl.ratios with norm_rate_upper_of_subexponential bounds every
earlier-vs-current logarithmic critical-orbit velocity difference by ε * stretch c n i * b^n. -/
public theorem goodScale_velocity_stability {K ε b : ℝ}
    (hK : 1 ≤ K) (hε : 0 < ε) (hb : 4 < b) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
      ∀ {c : ℂ}, c ∈ M → Subexponential c →
        ∀ᶠ n in atTop, GoodScale c K L C n →
          ∀ i < n, ‖velocity c i - velocity c n‖ ≤ ε * stretch c n i * b ^ n := by
  obtain ⟨L, C, hL, hC, hrat⟩ := ratios hK hε
  refine ⟨L, C, hL, hC, ?_⟩
  intro c hc hsub
  have hc2 : ‖c‖ ≤ 2 := critical_bound hc 0
  filter_upwards [norm_rate_upper_of_subexponential hc hsub hK hb] with n hn hg i hi
  have h1 := hrat hc2 hg.2.1 hi hg.2.2.1 hg.2.2.2
  have hdeep1 : Contacts.Deep c n 1 := fun k hk ↦ by
    have hdk := hg.2.2.1 k hk
    have : 1 * ‖critical n c‖ ≤ L * ‖critical n c‖ := by
      gcongr
      linarith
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

end
end MandelbrotArea.Periods
