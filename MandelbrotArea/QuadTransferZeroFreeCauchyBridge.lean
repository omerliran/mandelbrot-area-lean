module

public import MandelbrotArea.QuadTransferParameterDiskZeroBridge
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Quantitative Zero-Free Cauchy–Harnack Bounds for `critical`, `sample`, and `model` (Pass 29)

This module connects Pass 28's self-contained center-hitting theorems directly to
zero-free bounded disks (`clear c R₀ (q + 1)`, `RescalePowerBarrier.barrier`, and
`RescalePowerSampleDisk.sampling`):

1. **Self-Contained Quantitative Zero-Free Cauchy–Harnack Theorem:**
   - `zero_free_ball_deriv_sq_le`: for ANY entire `f : ℂ → ℂ`, `R₀ > 0`, `T > 0`,
     if `∀ w ∈ ball c R₀, f w ≠ 0 ∧ ‖f w‖ ≤ T`, then
     `(‖deriv f c‖ * R₀) ^ 2 ≤ 88 * T * ‖f c‖`.
   - `clear_disk_critical_deriv_sq_bound`: specialization to `f = critical q` on any
     `clear c R₀ (q + 1)` disk, and contrapositively a forced value-blowup lower bound.
2. **Applications to `sample n j`, `model n`, and `critical q` at `Contacts.Deep` Scales:**
   - `deep_sample_deriv_sq_bound_of_not_ample`: at every `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A`
     scale on `c ∉ attracting ∧ ¬Ample c`,
     `(‖deriv (sample n j) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ 88 * T * ‖sample n j c‖`.
   - `deep_model_deriv_sq_bound_of_not_ample`: specialization to `model n = sample n 0`.
   - `deep_barrier_critical_deriv_sq_bound_of_not_ample`: at every `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A`
     scale on `c ∉ attracting ∧ ¬Ample c`, every `q < k * (n + 1)` bounded by `T` on
     `ball c (proximity c n / (1 + δ))` satisfies
     `(‖deriv (critical q) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ 88 * T * ‖critical q c‖`.
   - `frontier_deep_model_and_sample_deriv_sq_bundle_of_not_ample`: fuses the new
     `sample n j` and `model n` Cauchy–Harnack bounds into Pass 25's `Clear.Core`-free
     frontier `Contacts.Deep` master bundle.
3. **Three New Planar Zero-Area Criteria:**
   - `infiniteReturns_deep_sample_deriv_sq_violation_null`
   - `infiniteReturns_deep_model_deriv_sq_violation_null`
   - `infiniteReturns_deep_barrier_critical_deriv_sq_violation_null`
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real

namespace MandelbrotArea.Periods

noncomputable section

open MandelbrotArea.Schottky
open MandelbrotArea.Periods.Surgery
open MandelbrotArea.Periods.Renorm.Recurrence
open Renorm Renorm.Envelope Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling
open Renorm.Visits.Rescaling.Span
open Renorm.Visits.Rescaling.Span.Powers
open Renorm.Visits.Rescaling.Span.Circuit
open Renorm.Visits.Rescaling.Span.Passage
open Renorm.Visits.Rescaling.Span.ClusterPath
open Renorm.Visits.Rescaling.Span.Signed
open Renorm.Visits.Rescaling.Span.Barrier
open Renorm.Visits.Rescaling.Growth
open Renorm.Visits.LocalCubic
open Ramified Ramified.Landing Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Contact

/-! ### 1. Self-Contained Quantitative Zero-Free Cauchy–Harnack Theorem -/

/-- Any entire function `f : ℂ → ℂ` that is zero-free and bounded by `T` on `ball c R₀`
satisfies the sharp quantitative Cauchy–Harnack bound
`(‖deriv f c‖ * R₀) ^ 2 ≤ 88 * T * ‖f c‖`. -/
public theorem zero_free_ball_deriv_sq_le
    {f : ℂ → ℂ} {c : ℂ} {R₀ T : ℝ}
    (hf : Differentiable ℂ f) (hR₀ : 0 < R₀) (hT : 0 < T)
    (hfree : ∀ w ∈ ball c R₀, f w ≠ 0)
    (hbd : ∀ w ∈ ball c R₀, ‖f w‖ ≤ T) :
    (‖deriv f c‖ * R₀) ^ 2 ≤ 88 * T * ‖f c‖ := by
  let M : ℝ := ‖deriv f c‖ * R₀
  have hM_nonneg : 0 ≤ M := by positivity
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
  · change M ^ 2 ≤ 88 * T * ‖f c‖
    rw [← hM0, sq, zero_mul]
    positivity
  -- Step 1: ordinary Cauchy bound on sphere c (R₀ / 2) gives M ≤ 2 * T
  have hhalf_sub : sphere c (R₀ / 2) ⊆ ball c R₀ := fun z hz ↦ by
    rw [mem_ball, mem_sphere.mp hz]
    linarith
  have hcauchy : ‖deriv f c‖ ≤ T / (R₀ / 2) :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hR₀) hf.diffContOnCl
      (fun z hz ↦ hbd z (hhalf_sub hz))
  have hM_le : M ≤ 2 * T := by
    have hmul := mul_le_mul_of_nonneg_right hcauchy hR₀.le
    have hsimp : T / (R₀ / 2) * R₀ = 2 * T := by
      field_simp [hR₀.ne']
    linarith
  -- Step 2: choose C₀ = 2 * T / M ≥ 1 and R = R₀ / (8 * C₀ + 3)
  let C₀ : ℝ := 2 * T / M
  have hC₀ : 1 ≤ C₀ := (one_le_div hM_pos).mpr hM_le
  have hden_pos : 0 < 8 * C₀ + 3 := by linarith
  let R : ℝ := R₀ / (8 * C₀ + 3)
  have hR_pos : 0 < R := div_pos hR₀ hden_pos
  have hsub_cl : closedBall c ((8 * C₀ + 2) * R) ⊆ ball c R₀ := by
    intro w hw
    rw [mem_ball]
    have hw_le : dist w c ≤ (8 * C₀ + 2) * R := mem_closedBall.mp hw
    have hlt : (8 * C₀ + 2) * R < R₀ := by
      dsimp only [R]
      rw [mul_div_assoc', div_lt_iff₀ hden_pos]
      nlinarith
    exact hw_le.trans_lt hlt
  have hsub_ball : ball c R ⊆ ball c R₀ :=
    ball_subset_ball (by dsimp only [R]; rw [div_le_iff₀ hden_pos]; nlinarith)
  -- Step 3: verify the linear value bound hypothesis of deriv_distortion_of_value_bound
  have hval_bd : ∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
      ‖f w‖ ≤ C₀ * ‖deriv f c‖ * ((8 * C₀ + 2) * R) := by
    intro w hw
    have hfw : ‖f w‖ ≤ T := hbd w (hsub_cl hw)
    have hrhs_eq : C₀ * ‖deriv f c‖ * ((8 * C₀ + 2) * R) =
        2 * T * (8 * C₀ + 2) / (8 * C₀ + 3) := by
      dsimp only [C₀, R, M]
      have hderiv_pos : 0 < ‖deriv f c‖ := by
        by_contra hle
        push Not at hle
        have h0 : ‖deriv f c‖ = 0 := le_antisymm hle (norm_nonneg _)
        have : M = 0 := by dsimp only [M]; rw [h0, zero_mul]
        linarith
      field_simp [hderiv_pos.ne', hR₀.ne', hden_pos.ne']
    rw [hrhs_eq, le_div_iff₀ hden_pos]
    nlinarith
  have hdist : ∀ w ∈ closedBall c R, ‖deriv f w - deriv f c‖ ≤ (1 / 2) * ‖deriv f c‖ :=
    deriv_distortion_of_value_bound hf hR_pos hC₀ hval_bd
  -- Step 4: since f has no zero on ball c R ⊆ ball c R₀, Pass 28 gives (1/4)*‖deriv f c‖*R ≤ ‖f c‖
  have hlower : (1 / 4) * ‖deriv f c‖ * R ≤ ‖f c‖ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨a, ha, hfa⟩ := exists_zero_in_ball_of_deriv_distortion hf hR_pos hlt hdist
    exact hfree a (hsub_ball ha) hfa
  -- Step 5: algebra from M / (4 * (8 * C₀ + 3)) ≤ ‖f c‖ and 3 ≤ 6 * T / M
  have hM_fc : M ≤ 4 * (8 * C₀ + 3) * ‖f c‖ := by
    have h1 : (1 / 4) * (M / (8 * C₀ + 3)) ≤ ‖f c‖ := by
      have heq : (1 / 4) * ‖deriv f c‖ * R = (1 / 4) * (M / (8 * C₀ + 3)) := by
        dsimp only [M, R]; ring
      linarith
    have h2 : M / (4 * (8 * C₀ + 3)) ≤ ‖f c‖ := by
      have heq : (1 / 4) * (M / (8 * C₀ + 3)) = M / (4 * (8 * C₀ + 3)) := by
        field_simp [hden_pos.ne']
      linarith
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have h3_le : (3 : ℝ) ≤ 6 * T / M := by
    rw [le_div_iff₀ hM_pos]
    linarith
  have h8C : 8 * C₀ + 3 ≤ 22 * T / M := by
    have heq : 8 * C₀ = 16 * T / M := by dsimp only [C₀]; ring
    have h22 : 16 * T / M + 6 * T / M = 22 * T / M := by ring
    linarith
  have hM_le2 : M ≤ 4 * (22 * T / M) * ‖f c‖ :=
    hM_fc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h8C (by norm_num)) (norm_nonneg _))
  have hmulM := mul_le_mul_of_nonneg_right hM_le2 hM_pos.le
  have hrhs_simp : 4 * (22 * T / M) * ‖f c‖ * M = 88 * T * ‖f c‖ := by
    field_simp [hM_pos.ne']
    ring
  rw [sq]
  linarith

/-- Specialization to `f = critical q` on any `clear c R₀ (q + 1)` disk:
if `clear c R₀ (q + 1)` and `∀ w ∈ ball c R₀, ‖critical q w‖ ≤ T`, then
`(‖deriv (critical q) c‖ * R₀) ^ 2 ≤ 88 * T * ‖critical q c‖`. -/
public theorem clear_disk_critical_deriv_sq_bound
    {c : ℂ} {q : ℕ} {R₀ T : ℝ} (hR₀ : 0 < R₀) (hT : 0 < T)
    (hclr : clear c R₀ (q + 1))
    (hbd : ∀ w ∈ ball c R₀, ‖critical q w‖ ≤ T) :
    (‖deriv (critical q) c‖ * R₀) ^ 2 ≤ 88 * T * ‖critical q c‖ :=
  zero_free_ball_deriv_sq_le (critical_entire q) hR₀ hT
    (fun w hw ↦ hclr w hw q (Nat.lt_succ_self q)) hbd

/-! ### 2. Applications to `sample n j`, `model n`, and `critical q` at `Contacts.Deep` Scales -/

/-- Quantitative Cauchy–Harnack bound on `sample n j` at `Contacts.Deep` scales on
`c ∉ attracting ∧ ¬Ample c`:
`(‖deriv (sample n j) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ 88 * T * ‖sample n j c‖`. -/
public theorem deep_sample_deriv_sq_bound_of_not_ample
    {j : ℕ} {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ B T : ℝ, 1 ≤ B ∧ 1 ≤ T ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        (‖deriv (sample n j) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ 88 * T * ‖sample n j c‖ := by
  obtain ⟨T, hT, hSam⟩ := Powers.sampling j hA hδ
  obtain ⟨B, hB, hS⟩ := hSam 1 one_pos
  refine ⟨B, T, hB, hT, fun {c} hna hnotA ↦ ?_⟩
  filter_upwards [hS hna hnotA] with n hn
  intro hDeep hDyn
  have h1δ : 0 < 1 + δ := by linarith
  have hR₀ : 0 < proximity c n / (1 + δ) := div_pos (proximity_pos hna n) h1δ
  have hdiff : Differentiable ℂ (sample n j) := fun z ↦ (Powers.sample_analytic n j z).differentiableAt
  exact zero_free_ball_deriv_sq_le hdiff hR₀ (zero_lt_one.trans_le hT)
    (fun w hw ↦ (hn hDeep hDyn w hw).1)
    (fun w hw ↦ (hn hDeep hDyn w hw).2.1)

/-- Quantitative Cauchy–Harnack bound on `model n` (since `model n = sample n 0`) at
`Contacts.Deep` scales on `c ∉ attracting ∧ ¬Ample c`:
`(‖deriv (model n) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ 88 * T * ‖model n c‖`. -/
public theorem deep_model_deriv_sq_bound_of_not_ample
    {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ B T : ℝ, 1 ≤ B ∧ 1 ≤ T ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        (‖deriv (model n) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ 88 * T * ‖model n c‖ := by
  obtain ⟨B, T, hB, hT, hS⟩ := deep_sample_deriv_sq_bound_of_not_ample (j := 0) hA hδ
  have hmod_eq : ∀ n : ℕ, sample n 0 = model n := fun n ↦ by
    ext z
    simp [Powers.sample, Powers.model, Powers.index]
  refine ⟨B, T, hB, hT, fun {c} hna hnotA ↦ ?_⟩
  filter_upwards [hS hna hnotA] with n hn
  simpa only [hmod_eq n] using hn

/-- Quantitative Cauchy–Harnack bound on `critical q` (for all `q < k * (n + 1)`) at
`Contacts.Deep` scales on `c ∉ attracting ∧ ¬Ample c` via `RescalePowerBarrier.barrier`:
if `‖critical q w‖ ≤ T` on `ball c (proximity c n / (1 + δ))`, then
`(‖deriv (critical q) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ 88 * T * ‖critical q c‖`. -/
public theorem deep_barrier_critical_deriv_sq_bound_of_not_ample
    {k : ℕ} {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        ∀ (q : ℕ) (T : ℝ), q < k * (n + 1) → 0 < T →
          (∀ w ∈ ball c (proximity c n / (1 + δ)), ‖critical q w‖ ≤ T) →
          (‖deriv (critical q) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ 88 * T * ‖critical q c‖ := by
  obtain ⟨B, hB, hBar⟩ := Powers.barrier k hA hδ
  refine ⟨B, hB, fun {c} hna hnotA ↦ ?_⟩
  filter_upwards [hBar hna hnotA] with n hn
  intro hDeep hDyn q T hqk hT hbd
  have h1δ : 0 < 1 + δ := by linarith
  have hR₀ : 0 < proximity c n / (1 + δ) := div_pos (proximity_pos hna n) h1δ
  have hfree : ∀ w ∈ ball c (proximity c n / (1 + δ)), critical q w ≠ 0 := by
    intro w hw hzero
    have hlt : dist w c < proximity c n / (1 + δ) := mem_ball.mp hw
    have hmul : (1 + δ) * dist w c < proximity c n := by
      rwa [lt_div_iff₀ h1δ, mul_comm] at hlt
    exact (hn hDeep hDyn w q hqk hzero).not_gt hmul
  exact zero_free_ball_deriv_sq_le (critical_entire q) hR₀ hT hfree hbd

/-- Frontier `Contacts.Deep` master upgrade (still `Clear.Core`-free):
fuses our new quantitative Cauchy–Harnack bounds on `sample n j` and `model n` into
Pass 25's frontier `Contacts.Deep` bundle (quiet gain + `Circuit.window` + barrier +
sample-disk + escape-vs-flatness). -/
public theorem frontier_deep_model_and_sample_deriv_sq_bundle_of_not_ample
    {A δ ε δ_i ε_s δ_g L_c : ℝ} {k j k_c : ℕ}
    (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) (hδi0 : 0 < δ_i) (hδi1 : δ_i < 1)
    (hεs : 0 < ε_s) (hδg : 0 < δ_g) (hLc : 1 ≤ L_c) :
    ∃ B T_s T_m L : ℝ, 1 ≤ B ∧ 1 ≤ T_s ∧ 1 ≤ T_m ∧ 1 ≤ L ∧
      ∀ {c : ℂ}, c ∈ frontier MandelbrotArea.M → ¬Ample c →
        ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
          Contacts.gain c n < δ_g ∧
          (‖deriv (sample n j) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ 88 * T_s * ‖sample n j c‖ ∧
          (‖deriv (model n) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ 88 * T_m * ‖model n c‖ ∧
          (∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsCompact S → IsPreconnected S →
            c ∈ S → S ⊆ closedBall c (L_c * D) → (∀ y ∈ S, clear y (9 * D) (n + 1)) →
            ∀ x ∈ solid S, ∀ i < k_c * (n + 1), critical i x ≠ 0) ∧
          (∀ a : ℂ, ∀ i < k * (n + 1), critical i a = 0 →
            proximity c n < (1 + δ) * dist a c) ∧
          ((model n c ∉ MandelbrotArea.M ∧ (1 / 1024 : ℝ) < ‖model n c‖ ∧ ‖model n c‖ ≤ A ∧
              ‖critical j (model n c)‖ ≤ T_s + ε_s) ∨
            (((1 / 1024 : ℝ) < ‖model n c‖ ∧ ‖model n c‖ ≤ A) ∧
              ∀ a : ℂ, (1 + δ) * dist a c ≤ proximity c n → dist (model n a) (model n c) < ε)) := by
  obtain ⟨B₁, T₁, L, hB₁, hT₁, hL, hFr⟩ :=
    frontier_deep_model_escape_or_flat_with_circuit_window_and_quiet_gain_of_not_ample
      (k := k) (j := j) (k_c := k_c) hA hδ hε hδi0 hδi1 hεs hδg hLc
  obtain ⟨B₂, T₂, hB₂, hT₂, hSamSq⟩ := deep_sample_deriv_sq_bound_of_not_ample (j := j) hA hδ
  obtain ⟨B₃, T_m, hB₃, hTm, hModSq⟩ := deep_model_deriv_sq_bound_of_not_ample hA hδ
  let B := max B₁ (max B₂ B₃)
  let T_s := max T₁ T₂
  have hB : 1 ≤ B := hB₁.trans (le_max_left _ _)
  have hTs : 1 ≤ T_s := hT₁.trans (le_max_left _ _)
  refine ⟨B, T_s, T_m, L, hB, hTs, hTm, hL, fun {c} hfr hna ↦ ?_⟩
  have hexc : c ∈ exceptional := frontier_subset hfr
  filter_upwards [
    hFr hfr hna,
    hSamSq hexc.2 hna,
    hModSq hexc.2 hna
  ] with n hF hSS hMS
  intro hDeep hDyn
  have hD1 : Contacts.Deep c n B₁ := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans (hDeep i hi)
  have hD2 : Contacts.Deep c n B₂ := fun i hi ↦
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)).trans
      (hDeep i hi)
  have hD3 : Contacts.Deep c n B₃ := fun i hi ↦
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)).trans
      (hDeep i hi)
  obtain ⟨hGain, hWin, hBar, _, _, _, hDich⟩ := hF hD1 hDyn
  have hSS' : (‖deriv (sample n j) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤
      88 * T_s * ‖sample n j c‖ := by
    have hle := hSS hD2 hDyn
    have hT2le : T₂ ≤ T_s := le_max_right _ _
    have hmul : 88 * T₂ * ‖sample n j c‖ ≤ 88 * T_s * ‖sample n j c‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT2le (by norm_num)) (norm_nonneg _)
    exact hle.trans hmul
  have hDich' : (model n c ∉ MandelbrotArea.M ∧ (1 / 1024 : ℝ) < ‖model n c‖ ∧
        ‖model n c‖ ≤ A ∧ ‖critical j (model n c)‖ ≤ T_s + ε_s) ∨
      (((1 / 1024 : ℝ) < ‖model n c‖ ∧ ‖model n c‖ ≤ A) ∧
        ∀ a : ℂ, (1 + δ) * dist a c ≤ proximity c n → dist (model n a) (model n c) < ε) := by
    rcases hDich with ⟨h1, h2, h3, h4⟩ | hflat
    · exact Or.inl ⟨h1, h2, h3, h4.trans (add_le_add (le_max_left _ _) le_rfl)⟩
    · exact Or.inr hflat
  exact ⟨hGain, hSS', hMS hD3 hDyn, hWin, hBar, hDich'⟩

/-! ### 3. Three New Planar Zero-Area Criteria -/

/-- Planar zero-area criterion for violating our Cauchy–Harnack bound on `sample n j` at
`Contacts.Deep` scales. -/
public theorem infiniteReturns_deep_sample_deriv_sq_violation_null
    {j : ℕ} {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ T : ℝ, 1 ≤ T ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
          Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧
          88 * T * ‖sample n j c‖ <
            (‖deriv (sample n j) c‖ * (proximity c n / (1 + δ))) ^ 2} = 0 := by
  obtain ⟨B, T, hB, hT, hSq⟩ := deep_sample_deriv_sq_bound_of_not_ample (j := j) hA hδ
  refine ⟨T, hT, measure_mono_null (fun c hc ↦ ?_) ample_null⟩
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDeep, hDyn, hlt⟩, hle⟩ :=
    ((hc.2 B hB).and_eventually (hSq hc.1.exceptional_mem.2 hna)).exists
  exact hlt.not_ge (hle hDeep hDyn)

/-- Planar zero-area criterion for violating our Cauchy–Harnack bound on `model n` at
`Contacts.Deep` scales. -/
public theorem infiniteReturns_deep_model_deriv_sq_violation_null
    {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ T : ℝ, 1 ≤ T ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
          Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧
          88 * T * ‖model n c‖ <
            (‖deriv (model n) c‖ * (proximity c n / (1 + δ))) ^ 2} = 0 := by
  obtain ⟨B, T, hB, hT, hSq⟩ := deep_model_deriv_sq_bound_of_not_ample hA hδ
  refine ⟨T, hT, measure_mono_null (fun c hc ↦ ?_) ample_null⟩
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDeep, hDyn, hlt⟩, hle⟩ :=
    ((hc.2 B hB).and_eventually (hSq hc.1.exceptional_mem.2 hna)).exists
  exact hlt.not_ge (hle hDeep hDyn)

/-- Planar zero-area criterion for violating our Cauchy–Harnack bound on `critical q`
(`q < k * (n + 1)`) at `Contacts.Deep` scales via `RescalePowerBarrier.barrier`. -/
public theorem infiniteReturns_deep_barrier_critical_deriv_sq_violation_null
    {k : ℕ} {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
        Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧
        ∃ (q : ℕ) (T : ℝ), q < k * (n + 1) ∧ 0 < T ∧
          (∀ w ∈ ball c (proximity c n / (1 + δ)), ‖critical q w‖ ≤ T) ∧
          88 * T * ‖critical q c‖ <
            (‖deriv (critical q) c‖ * (proximity c n / (1 + δ))) ^ 2} = 0 := by
  obtain ⟨B, hB, hSq⟩ := deep_barrier_critical_deriv_sq_bound_of_not_ample (k := k) hA hδ
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDeep, hDyn, q, T, hqk, hT, hbd, hlt⟩, hle⟩ :=
    ((hc.2 B hB).and_eventually (hSq hc.1.exceptional_mem.2 hna)).exists
  exact hlt.not_ge (hle hDeep hDyn q T hqk hT hbd)

end
end MandelbrotArea.Periods
