module

public import MandelbrotArea.QuadTransferBarrierTransversalityBridge
public import MandelbrotArea.InverseBranchNull
public import MandelbrotArea.SingleBranchPerturbNull
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Parameter-Disk Center-Hitting, Zero-Free Distortion Obstructions, and Pass 28 Master Fusion

This module attacks the dynamical→parameter disk/zero transfer gap directly with
self-contained complex analysis (MVT + Maximum Modulus Principle on `f⁻¹`) combined
with `PostcriticalTransversalityNull`, `RescalePowerBarrier`, `InverseBranchNull`,
and `SingleBranchPerturbNull`:

1. **Self-Contained Complex-Analytic Zero-Hitting Theorems:**
   - `exists_zero_in_ball_of_deriv_distortion`: any entire `f : ℂ → ℂ` with
     `‖f c‖ < (1 / 4) * ‖deriv f c‖ * R` and relative derivative distortion
     `‖deriv f w - deriv f c‖ ≤ (1 / 2) * ‖deriv f c‖` on `closedBall c R`
     has an exact zero `a ∈ ball c R`.
   - `exists_center_in_ball_of_deriv_distortion`: specialization to `f = critical q`,
     yielding a hyperbolic center `a ∈ ball c R` (`critical q a = 0`).
   - `exists_center_in_ball_of_deriv_doubling` & `exists_center_in_ball_of_value_bound`:
     upgrades via `PostcriticalTransversalityNull.deriv_distortion_of_ball_bound` and
     `deriv_distortion_of_value_bound` (the latter needing NO derivative bound at `w ≠ c`).
2. **Quantitative Zero-Free Obstructions & Zero-Area Criteria at `Contacts.Deep` Scales:**
   - `deep_barrier_forces_distortion_and_value_failure_of_not_ample`: pairing our
     center-hitting theorem with `RescalePowerBarrier.barrier` shows that at every
     `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scale on `c ∉ attracting ∧ ¬Ample c`,
     every `q < k * (n + 1)` with `4 * (1 + δ) * ‖critical q c‖ < ‖deriv (critical q) c‖ * proximity c n`
     MUST violate relative derivative distortion, derivative doubling, AND linear value bounds!
   - `infiniteReturns_deep_center_hitting_distortion_null` &
     `infiniteReturns_deep_center_hitting_value_bound_null`: matching planar zero-area criteria.
3. **Pass 28 Master `↔` Obstruction Equivalence:**
   - `infiniteReturns_null_iff_master_pass28_obstruction`: strengthens Pass 27's
     `infiniteReturns_null_iff_master_pass27_obstruction` with the negations of
     `InverseBranchNull.infiniteReturns_inverse_branch_null` and
     `SingleBranchPerturbNull.infiniteReturns_single_inverse_branch_perturb_null`.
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

/-! ### 1. Self-Contained Parameter-Disk Center-Hitting Theorems -/

/-- Any entire function `f : ℂ → ℂ` with `‖f c‖ < (1 / 4) * ‖deriv f c‖ * R` and
relative derivative distortion `‖deriv f w - deriv f c‖ ≤ (1 / 2) * ‖deriv f c‖` on
`closedBall c R` must vanish at some point `a ∈ ball c R`. -/
public theorem exists_zero_in_ball_of_deriv_distortion
    {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : Differentiable ℂ f) (hR : 0 < R)
    (hval : ‖f c‖ < (1 / 4) * ‖deriv f c‖ * R)
    (hdist : ∀ w ∈ closedBall c R, ‖deriv f w - deriv f c‖ ≤ (1 / 2) * ‖deriv f c‖) :
    ∃ a ∈ ball c R, f a = 0 := by
  -- Step 1: linear approximation on closedBall c R via MVT on g(w) = f(w) - deriv f c * w
  let g : ℂ → ℂ := fun w ↦ f w - deriv f c * w
  have hg_diff : Differentiable ℂ g := hf.sub (differentiable_const (deriv f c) |>.mul differentiable_id)
  have hg_deriv : ∀ w : ℂ, deriv g w = deriv f w - deriv f c := fun w ↦ by
    have h1 : HasDerivAt (fun t : ℂ ↦ deriv f c * t) (deriv f c) w := by
      simpa using (hasDerivAt_id w).const_mul (deriv f c)
    exact ((hf w).hasDerivAt.sub h1).deriv
  have hg_bd : ∀ w ∈ closedBall c R, ‖deriv g w‖ ≤ (1 / 2) * ‖deriv f c‖ := by
    intro w hw
    rw [hg_deriv]
    exact hdist w hw
  -- Step 2: on sphere c R, ‖f w‖ > ‖f c‖
  have hsphere : ∀ w ∈ sphere c R, ‖f c‖ < ‖f w‖ := by
    intro w hw
    have hw_cl : w ∈ closedBall c R := sphere_subset_closedBall hw
    have hmvt : ‖g w - g c‖ ≤ ((1 / 2) * ‖deriv f c‖) * ‖w - c‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ hg_diff u) hg_bd
        (convex_closedBall c R) (mem_closedBall_self hR.le) hw_cl
    have hgw_eq : g w - g c = f w - f c - deriv f c * (w - c) := by
      dsimp only [g]; ring
    rw [hgw_eq] at hmvt
    have hwc : ‖w - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hw
    rw [hwc] at hmvt
    have htri1 : ‖deriv f c * (w - c)‖ ≤ ‖f w - f c‖ + ‖f w - f c - deriv f c * (w - c)‖ := by
      have hsub := norm_sub_le (f w - f c) (f w - f c - deriv f c * (w - c))
      have heq : (f w - f c) - (f w - f c - deriv f c * (w - c)) = deriv f c * (w - c) := by ring
      rw [heq] at hsub
      exact hsub
    have htri2 : ‖f w - f c‖ ≤ ‖f w‖ + ‖f c‖ := norm_sub_le (f w) (f c)
    rw [norm_mul, hwc] at htri1
    linarith
  -- Step 3: Minimum Modulus Principle via Maximum Modulus Principle on (f w)⁻¹
  by_contra hno
  push Not at hno
  have hno_cl : ∀ w ∈ closedBall c R, f w ≠ 0 := by
    intro w hw
    rcases eq_or_lt_of_le (mem_closedBall.mp hw) with heq | hlt
    · have hfc_lt : ‖f c‖ < ‖f w‖ := hsphere w (mem_sphere.mpr heq)
      exact norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hfc_lt)
    · exact hno w (mem_ball.mpr hlt)
  have hfc_pos : 0 < ‖f c‖ := norm_pos_iff.mpr (hno c (mem_ball_self hR))
  have hinv_diff : DiffContOnCl ℂ (fun w ↦ (f w)⁻¹) (ball c R) := by
    have hcl_eq : closure (ball c R) = closedBall c R := closure_ball c hR.ne'
    refine ⟨?_, ?_⟩
    · intro w hw
      exact (hf w).differentiableWithinAt.inv (hno w hw)
    · rw [hcl_eq]
      exact hf.continuous.continuousOn.inv₀ hno_cl
  -- Pick the max of ‖(f w)⁻¹‖ on the compact sphere
  have hsphere_ne : (sphere c R).Nonempty := NormedSpace.sphere_nonempty.mpr hR.le
  have hcont_sphere : ContinuousOn (fun w ↦ ‖(f w)⁻¹‖) (sphere c R) :=
    (hf.continuous.continuousOn.inv₀ (fun w hw ↦ hno_cl w (sphere_subset_closedBall hw))).norm
  obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_sphere c R).exists_isMaxOn hsphere_ne hcont_sphere
  have hle_max : ‖(f c)⁻¹‖ ≤ ‖(f w₀)⁻¹‖ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv_diff ?_
      (subset_closure (mem_ball_self hR))
    intro w hw
    rw [frontier_ball c hR.ne'] at hw
    exact hmax hw
  rw [norm_inv, norm_inv] at hle_max
  have hfw₀_pos : 0 < ‖f w₀‖ := norm_pos_iff.mpr (hno_cl w₀ (sphere_subset_closedBall hw₀))
  have hfc_ge : ‖f w₀‖ ≤ ‖f c‖ := (inv_le_inv₀ hfc_pos hfw₀_pos).mp hle_max
  exact (hsphere w₀ hw₀).not_ge hfc_ge

/-- Specialization of `exists_zero_in_ball_of_deriv_distortion` to `f = critical q`:
produces an exact hyperbolic center `a ∈ ball c R` of period `q` (`critical q a = 0`). -/
public theorem exists_center_in_ball_of_deriv_distortion
    {c : ℂ} {q : ℕ} {R : ℝ} (hR : 0 < R)
    (hval : ‖critical q c‖ < (1 / 4) * ‖deriv (critical q) c‖ * R)
    (hdist : ∀ w ∈ closedBall c R,
      ‖deriv (critical q) w - deriv (critical q) c‖ ≤ (1 / 2) * ‖deriv (critical q) c‖) :
    ∃ a ∈ ball c R, critical q a = 0 :=
  exists_zero_in_ball_of_deriv_distortion (critical_entire q) hR hval hdist

/-- Derivative-doubling center-hitting criterion for `critical q`:
a uniform upper bound `‖deriv (critical q) w‖ ≤ C₁ * ‖deriv (critical q) c‖` on
`closedBall c ((2 * C₁ + 1) * R)` together with `‖critical q c‖ < (1 / 4) * ‖deriv (critical q) c‖ * R`
forces a hyperbolic center `a ∈ ball c R` of period `q`. -/
public theorem exists_center_in_ball_of_deriv_doubling
    {c : ℂ} {q : ℕ} {R C₁ : ℝ} (hR : 0 < R) (hC₁ : 1 ≤ C₁)
    (hval : ‖critical q c‖ < (1 / 4) * ‖deriv (critical q) c‖ * R)
    (hdoub : ∀ w ∈ closedBall c ((2 * C₁ + 1) * R),
      ‖deriv (critical q) w‖ ≤ C₁ * ‖deriv (critical q) c‖) :
    ∃ a ∈ ball c R, critical q a = 0 := by
  have hdf : Differentiable ℂ (deriv (critical q)) :=
    differentiableOn_univ.mp
      (((critical_entire q).differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn)
  exact exists_center_in_ball_of_deriv_distortion hR hval
    (deriv_distortion_of_ball_bound hdf hR hC₁ hdoub)

/-- Value-only center-hitting criterion for `critical q` (NO derivative bound at `w ≠ c`):
a scale-natural linear value bound `‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R)`
on `closedBall c ((8 * C₀ + 2) * R)` together with `‖critical q c‖ < (1 / 4) * ‖deriv (critical q) c‖ * R`
forces a hyperbolic center `a ∈ ball c R` of period `q`. -/
public theorem exists_center_in_ball_of_value_bound
    {c : ℂ} {q : ℕ} {R C₀ : ℝ} (hR : 0 < R) (hC₀ : 1 ≤ C₀)
    (hval : ‖critical q c‖ < (1 / 4) * ‖deriv (critical q) c‖ * R)
    (hbd : ∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
      ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R)) :
    ∃ a ∈ ball c R, critical q a = 0 :=
  exists_center_in_ball_of_deriv_distortion hR hval
    (deriv_distortion_of_value_bound (critical_entire q) hR hC₀ hbd)

/-! ### 2. Quantitative Zero-Free Obstructions & Zero-Area Criteria at `Contacts.Deep` Scales -/

/-- Pairing `exists_center_in_ball_of_deriv_distortion` / `exists_center_in_ball_of_value_bound`
with `RescalePowerBarrier.barrier`: on `c ∉ attracting ∧ ¬Ample c`, at every
`Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scale, every `q < k * (n + 1)` with
`4 * (1 + δ) * ‖critical q c‖ < ‖deriv (critical q) c‖ * proximity c n` MUST fail
relative derivative distortion, derivative doubling, AND linear value bounds on
`R = proximity c n / (1 + δ)`. -/
public theorem deep_barrier_forces_distortion_and_value_failure_of_not_ample
    {k : ℕ} {A δ C₁ C₀ : ℝ}
    (hA : 1 ≤ A) (hδ : 0 < δ) (hC₁ : 1 ≤ C₁) (hC₀ : 1 ≤ C₀) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        let R : ℝ := proximity c n / (1 + δ)
        ∀ q < k * (n + 1),
          4 * (1 + δ) * ‖critical q c‖ < ‖deriv (critical q) c‖ * proximity c n →
          (∃ w ∈ closedBall c R,
            (1 / 2) * ‖deriv (critical q) c‖ < ‖deriv (critical q) w - deriv (critical q) c‖) ∧
          (∃ w ∈ closedBall c ((2 * C₁ + 1) * R),
            C₁ * ‖deriv (critical q) c‖ < ‖deriv (critical q) w‖) ∧
          (∃ w ∈ closedBall c ((8 * C₀ + 2) * R),
            C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R) < ‖critical q w‖) := by
  obtain ⟨B, hB, hBar⟩ := Powers.barrier k hA hδ
  refine ⟨B, hB, fun {c} hna hnotA ↦ ?_⟩
  filter_upwards [hBar hna hnotA] with n hB_n
  intro hDeep hDyn R q hqk hval_in
  have h1δ : 0 < 1 + δ := by linarith
  have hR : 0 < proximity c n / (1 + δ) := div_pos (proximity_pos hna n) h1δ
  have hval : ‖critical q c‖ < (1 / 4) * ‖deriv (critical q) c‖ * (proximity c n / (1 + δ)) := by
    have hmul : (1 / 4) * ‖deriv (critical q) c‖ * (proximity c n / (1 + δ)) =
        (‖deriv (critical q) c‖ * proximity c n) / (4 * (1 + δ)) := by field_simp [h1δ.ne']
    rw [hmul, lt_div_iff₀ (by positivity)]
    linarith
  have hno_center : ¬∃ a ∈ ball c (proximity c n / (1 + δ)), critical q a = 0 := by
    rintro ⟨a, ha, hzero⟩
    have hlt : dist a c < proximity c n / (1 + δ) := mem_ball.mp ha
    have hle : (1 + δ) * dist a c < proximity c n := by
      rwa [lt_div_iff₀ h1δ, mul_comm] at hlt
    exact (hB_n hDeep hDyn a q hqk hzero).not_gt hle
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    exact hno_center (exists_center_in_ball_of_deriv_distortion hR hval h)
  · by_contra h
    push Not at h
    exact hno_center (exists_center_in_ball_of_deriv_doubling hR hC₁ hval h)
  · by_contra h
    push Not at h
    exact hno_center (exists_center_in_ball_of_value_bound hR hC₀ hval h)

/-- Planar zero-area criterion: `InfiniteReturns` parameters that, for every `B ≥ 1`,
frequently admit `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` and a period `q < k * (n + 1)`
with `4 * (1 + δ) * ‖critical q c‖ < ‖deriv (critical q) c‖ * proximity c n` and
`1/2`-relative derivative distortion on `closedBall c (proximity c n / (1 + δ))`
have planar Lebesgue measure zero. -/
public theorem infiniteReturns_deep_center_hitting_distortion_null
    {k : ℕ} {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
        Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧
        ∃ q < k * (n + 1),
          4 * (1 + δ) * ‖critical q c‖ < ‖deriv (critical q) c‖ * proximity c n ∧
          ∀ w ∈ closedBall c (proximity c n / (1 + δ)),
            ‖deriv (critical q) w - deriv (critical q) c‖ ≤ (1 / 2) * ‖deriv (critical q) c‖} = 0 := by
  obtain ⟨B, hB, hFail⟩ :=
    deep_barrier_forces_distortion_and_value_failure_of_not_ample (k := k) hA hδ le_rfl le_rfl
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDeep, hDyn, q, hqk, hval, hdist⟩, hF⟩ :=
    ((hc.2 B hB).and_eventually (hFail hc.1.exceptional_mem.2 hna)).exists
  obtain ⟨⟨w, hw, hgt⟩, _, _⟩ := hF hDeep hDyn q hqk hval
  exact hgt.not_ge (hdist w hw)

/-- Value-only planar zero-area criterion: same as `infiniteReturns_deep_center_hitting_distortion_null`
but requiring ONLY a linear value bound on `critical q` (no derivative bound at `w ≠ c`). -/
public theorem infiniteReturns_deep_center_hitting_value_bound_null
    {k : ℕ} {A δ C₀ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hC₀ : 1 ≤ C₀) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
        Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧
        let R : ℝ := proximity c n / (1 + δ)
        ∃ q < k * (n + 1),
          4 * (1 + δ) * ‖critical q c‖ < ‖deriv (critical q) c‖ * proximity c n ∧
          ∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
            ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R)} = 0 := by
  obtain ⟨B, hB, hFail⟩ :=
    deep_barrier_forces_distortion_and_value_failure_of_not_ample (k := k) hA hδ le_rfl hC₀
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDeep, hDyn, q, hqk, hval, hbd⟩, hF⟩ :=
    ((hc.2 B hB).and_eventually (hFail hc.1.exceptional_mem.2 hna)).exists
  obtain ⟨_, _, ⟨w, hw, hgt⟩⟩ := hF hDeep hDyn q hqk hval
  exact hgt.not_ge (hbd w hw)

/-! ### 3. Pass 28 Master `↔` Obstruction Equivalence -/

/-- Master exact equivalence strengthening Pass 27's
`infiniteReturns_null_iff_master_pass27_obstruction` with:
- our new `Contacts.Deep` parameter-disk distortion/value-bound failure obstruction,
- the negation of `InverseBranchNull.infiniteReturns_inverse_branch_null`, and
- the negation of `SingleBranchPerturbNull.infiniteReturns_single_inverse_branch_perturb_null`. -/
public theorem infiniteReturns_null_iff_master_pass28_obstruction :
    ∃ (A_sync A_pair B_pair A_res : ℝ),
      0 < A_sync ∧ 0 < A_pair ∧ 1 ≤ B_pair ∧ 1 ≤ A_res ∧
      (volume {c : ℂ | InfiniteReturns c} = 0 ↔
        volume {c : ℂ | InfiniteReturns c ∧ c ∈ coreExceptional ∧
          ¬Nonrecurrent c ∧
          ThickAt exceptional c ∧ Subexponential c ∧
          (∀ m : ℕ, Summable (fun U : ↑components ↦
            (1 + CenterPotential.reach c U) ^ (-((2 : ℝ) + ((m : ℝ) + 1)⁻¹)))) ∧
          Ramified.Landing.Synchronized c A_sync ∧
          PersistentPairs c ∧
          (∀ (N : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ →
            ∃ n z, 0 < n ∧ ‖z‖ < δ ∧ Slow c z n A_pair B_pair ∧ Both c z n N ε) ∧
          (∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 1 ≤ B ∧ ∀ (M : ℕ) (r : ℝ), 0 < r →
            ∃ᶠ n in atTop, ‖critical n c‖ < r ∧ ‖dyn c (n + 1)‖ ≤ A_res ∧ Shielded c n B ∧
              ∀ m ≤ M, proximity c (n - 1) < (1 + δ) * proximity c (n + 1 + m)) ∧
          (∀ η δ : ℝ, 0 < η → η < 1 → 0 < δ →
            ∀ᶠ k in atTop, ∀ {n : ℕ} {L : ℝ}, Guided c n k L η → Contacts.gain c k < δ) ∧
          (∀ (A ε B T : ℝ) (m : ℕ), 0 < A → 0 < ε → 1 ≤ T →
            ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A → ε ≤ Contacts.gain c n →
              Shielded c n B → Nested c n m T) ∧
          (∀ A ε : ℝ, 0 < A → 0 < ε → ∃ B : ℝ, 1 ≤ B ∧
            ∀ᶠ q in atTop, Leap c q B → 1 < 64 * ‖dyn c (q + 1)‖ ∧
              (‖dyn c (q + 1)‖ ≤ A → Contacts.gain c q < ε)) ∧
          (∀ᶠ n in atTop, ¬ ReturnJet.Reciprocal.Translation.GoodReturn c n) ∧
          (∀ K A δ : ℝ, 0 < K → 0 < A → 0 < δ →
            ∀ᶠ n in atTop, Contacts.Deep c n K → ‖dyn c (n + 1)‖ ≤ A → Contacts.gain c n < δ) ∧
          (∀ (q : ℕ) (δ A B : ℝ), 0 < q → 0 < δ → 0 < A → 1 ≤ B →
            ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A → δ ≤ Contacts.gain c n →
              ∃ j : ℕ, q * (j + 1) ≤ n ∧ B * ‖critical j c‖ < ‖critical n c‖) ∧
          (∀ (q : ℕ) (δ A δ_sp : ℝ), 0 < q → 0 < δ → 0 < A → 0 < δ_sp → δ_sp ≤ 1 →
            ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A → δ ≤ Contacts.gain c n → Arc.Spans c n q δ_sp) ∧
          (∀ (q N : ℕ) (δ A ε : ℝ), 0 < q → 0 < N → 0 < δ → 0 < A → 0 < ε →
            ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A → δ ≤ Contacts.gain c n →
              LocalCubic.Target.Initial c n q ε ∨ LocalCubic.Target.Run c n q N ε) ∧
          (∀ (L A : ℝ) (k : ℕ), 1 ≤ L → 1 ≤ A → ∃ B : ℝ, 1 ≤ B ∧
            ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A → Contacts.Deep c n B →
              ∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsCompact S → IsPreconnected S →
                c ∈ S → S ⊆ closedBall c (L * D) → (∀ y ∈ S, clear y (9 * D) (n + 1)) →
                ∀ x ∈ solid S, ∀ i < k * (n + 1), critical i x ≠ 0) ∧
          (∀ (L A : ℝ) (q : ℕ), 1 ≤ L → 1 ≤ A → 0 < q →
            ∃ δ_r : ℝ, 0 < δ_r ∧ ∀ {n : ℕ} {D : ℝ} {S : Set ℂ},
              0 < D → D < δ_r → S ⊆ closedBall c (L * D) → IsPreconnected S →
              IsCompact S → c ∈ S → (∀ y ∈ S, clear y (3 * D) (n + 1)) →
              (∀ y ∈ S, ∀ z ∈ ball y (2 * D), LocalCubic.Rate.Delayed z n q) → ‖dyn c (n + 1)‖ ≤ A →
              ∀ x ∈ solid S, ∀ i ≤ n, critical i x ≠ 0) ∧
          (∀ (k : ℕ) (A δ C₀ : ℝ), 1 ≤ A → 0 < δ → 1 ≤ C₀ → ∃ B : ℝ, 1 ≤ B ∧
            ∀ᶠ n in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
              let R : ℝ := proximity c n / (1 + δ)
              ∀ q < k * (n + 1),
                4 * (1 + δ) * ‖critical q c‖ < ‖deriv (critical q) c‖ * proximity c n →
                (∃ w ∈ closedBall c R,
                  (1 / 2) * ‖deriv (critical q) c‖ < ‖deriv (critical q) w - deriv (critical q) c‖) ∧
                (∃ w ∈ closedBall c ((8 * C₀ + 2) * R),
                  C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R) < ‖critical q w‖)) ∧
          ¬(Summable (fun k : ℕ ↦ ‖(dyn c k)⁻¹‖) ∧
            (1 : ℂ) + (∑' k : ℕ, (dyn c (k + 1))⁻¹) ≠ 0 ∧
            ∃ K : ℝ, 1 ≤ K ∧ ∀ (N : ℕ) (B : ℝ),
              ∃ (q : ℕ) (Δ : ℝ) (g : ℂ → ℂ),
                N ≤ q ∧ 0 < Δ ∧
                B ≤ Δ * ‖dyn c q‖ ∧
                ‖critical q c‖ * ‖dyn c q‖ ≤ K / 672 ∧
                AnalyticOnNhd ℂ g (ball (critical q c) Δ) ∧
                InjOn g (ball (critical q c) Δ) ∧
                g (critical q c) = c ∧
                (∀ y ∈ ball (critical q c) Δ, (quad c)^[q] (g y) = y)) ∧
          ¬(∃ C₀ C_d K : ℝ, 1 ≤ C₀ ∧ 1 ≤ C_d ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
            ∃ (q : ℕ) (Δ : ℝ),
              0 < Δ ∧ deriv (critical q) c ≠ 0 ∧
              let M_d : ℝ := 7 * C_d * ‖dyn c q‖
              let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
              R ≤ δ ∧
              (∀ w ∈ closedBall c R, dyn w q ≠ 0 ∧ ‖dyn w q‖ ≤ C_d * ‖dyn c q‖ ∧
                1 / 78 ≤ Δ * ‖dyn w q‖ ∧
                ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball (critical q w) Δ) ∧
                  InjOn g (ball (critical q w) Δ) ∧ g (critical q w) = w ∧
                  ∀ y ∈ ball (critical q w) Δ, (quad w)^[q] (g y) = y) ∧
              ‖critical q c‖ * ‖dyn c q‖ ≤ K / (224 * C_d) ∧
              (∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
                ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R))) ∧
          ¬(∃ C₀ α K : ℝ, 1 ≤ C₀ ∧ 0 ≤ α ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
            ∃ (q : ℕ) (Δ : ℝ) (g : ℂ → ℂ),
              0 < Δ ∧ deriv (critical q) c ≠ 0 ∧
              let M_d : ℝ := 7 * (1 + 2 * α) * ‖dyn c q‖
              let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
              R ≤ δ ∧
              1 / 48 ≤ Δ * ‖dyn c q‖ ∧
              K ≤ 3 * Δ * ‖deriv (critical q) c‖ ∧
              AnalyticOnNhd ℂ g (ball (critical q c) Δ) ∧
              InjOn g (ball (critical q c) Δ) ∧
              g (critical q c) = c ∧
              (∀ y ∈ ball (critical q c) Δ, (quad c)^[q] (g y) = y) ∧
              (∀ w ∈ closedBall c R, ∀ y ∈ ball (critical q c) Δ,
                ‖(quad w)^[q] (g y) - y‖ ≤ α * Δ) ∧
              ‖critical q c‖ * ‖dyn c q‖ ≤ K / (224 * (1 + 2 * α)) ∧
              (∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
                ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R)))} = 0) := by
  obtain ⟨A_sync, A_pair, B_pair, A_res, hAs, hAp, hBp, hAr, hiff⟩ :=
    infiniteReturns_null_iff_master_pass27_obstruction
  refine ⟨A_sync, A_pair, B_pair, A_res, hAs, hAp, hBp, hAr, ?_⟩
  constructor
  · intro h0
    exact measure_mono_null (fun c hc ↦ hc.1) h0
  · intro hmaster
    rw [hiff]
    let S_ib : Set ℂ := {c : ℂ | InfiniteReturns c ∧
      ∃ C₀ C_d K : ℝ, 1 ≤ C₀ ∧ 1 ≤ C_d ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (q : ℕ) (Δ : ℝ),
          0 < Δ ∧ deriv (critical q) c ≠ 0 ∧
          let M_d : ℝ := 7 * C_d * ‖dyn c q‖
          let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
          R ≤ δ ∧
          (∀ w ∈ closedBall c R, dyn w q ≠ 0 ∧ ‖dyn w q‖ ≤ C_d * ‖dyn c q‖ ∧
            1 / 78 ≤ Δ * ‖dyn w q‖ ∧
            ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball (critical q w) Δ) ∧
              InjOn g (ball (critical q w) Δ) ∧ g (critical q w) = w ∧
              ∀ y ∈ ball (critical q w) Δ, (quad w)^[q] (g y) = y) ∧
          ‖critical q c‖ * ‖dyn c q‖ ≤ K / (224 * C_d) ∧
          (∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
            ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R))}
    let S_sp : Set ℂ := {c : ℂ | InfiniteReturns c ∧
      ∃ C₀ α K : ℝ, 1 ≤ C₀ ∧ 0 ≤ α ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (q : ℕ) (Δ : ℝ) (g : ℂ → ℂ),
          0 < Δ ∧ deriv (critical q) c ≠ 0 ∧
          let M_d : ℝ := 7 * (1 + 2 * α) * ‖dyn c q‖
          let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
          R ≤ δ ∧
          1 / 48 ≤ Δ * ‖dyn c q‖ ∧
          K ≤ 3 * Δ * ‖deriv (critical q) c‖ ∧
          AnalyticOnNhd ℂ g (ball (critical q c) Δ) ∧
          InjOn g (ball (critical q c) Δ) ∧
          g (critical q c) = c ∧
          (∀ y ∈ ball (critical q c) Δ, (quad c)^[q] (g y) = y) ∧
          (∀ w ∈ closedBall c R, ∀ y ∈ ball (critical q c) Δ,
            ‖(quad w)^[q] (g y) - y‖ ≤ α * Δ) ∧
          ‖critical q c‖ * ‖dyn c q‖ ≤ K / (224 * (1 + 2 * α)) ∧
          (∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
            ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R))}
    have hib0 : volume S_ib = 0 := infiniteReturns_inverse_branch_null
    have hsp0 : volume S_sp = 0 := infiniteReturns_single_inverse_branch_perturb_null
    have hunion0 : volume ((_ ∪ S_ib) ∪ S_sp) = 0 :=
      measure_union_null (measure_union_null hmaster hib0) hsp0
    refine measure_mono_null ?_ hunion0
    rintro c ⟨hinf, hcore, hnr, hth, hsub, hpot, hsync, hpp, hsb, hres, hgui, hnest, hleap, hng,
      hdeep, hearly, hsp_arc, hrun, hcirc, hrate, htrans, _, _⟩
    by_cases hib :
        ∃ C₀ C_d K : ℝ, 1 ≤ C₀ ∧ 1 ≤ C_d ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
          ∃ (q : ℕ) (Δ : ℝ),
            0 < Δ ∧ deriv (critical q) c ≠ 0 ∧
            let M_d : ℝ := 7 * C_d * ‖dyn c q‖
            let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
            R ≤ δ ∧
            (∀ w ∈ closedBall c R, dyn w q ≠ 0 ∧ ‖dyn w q‖ ≤ C_d * ‖dyn c q‖ ∧
              1 / 78 ≤ Δ * ‖dyn w q‖ ∧
              ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball (critical q w) Δ) ∧
                InjOn g (ball (critical q w) Δ) ∧ g (critical q w) = w ∧
                ∀ y ∈ ball (critical q w) Δ, (quad w)^[q] (g y) = y) ∧
            ‖critical q c‖ * ‖dyn c q‖ ≤ K / (224 * C_d) ∧
            (∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
              ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R))
    · exact Or.inl (Or.inr ⟨hinf, hib⟩)
    · by_cases hsp :
          ∃ C₀ α K : ℝ, 1 ≤ C₀ ∧ 0 ≤ α ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
            ∃ (q : ℕ) (Δ : ℝ) (g : ℂ → ℂ),
              0 < Δ ∧ deriv (critical q) c ≠ 0 ∧
              let M_d : ℝ := 7 * (1 + 2 * α) * ‖dyn c q‖
              let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
              R ≤ δ ∧
              1 / 48 ≤ Δ * ‖dyn c q‖ ∧
              K ≤ 3 * Δ * ‖deriv (critical q) c‖ ∧
              AnalyticOnNhd ℂ g (ball (critical q c) Δ) ∧
              InjOn g (ball (critical q c) Δ) ∧
              g (critical q c) = c ∧
              (∀ y ∈ ball (critical q c) Δ, (quad c)^[q] (g y) = y) ∧
              (∀ w ∈ closedBall c R, ∀ y ∈ ball (critical q c) Δ,
                ‖(quad w)^[q] (g y) - y‖ ≤ α * Δ) ∧
              ‖critical q c‖ * ‖dyn c q‖ ≤ K / (224 * (1 + 2 * α)) ∧
              (∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
                ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R))
      · exact Or.inr ⟨hinf, hsp⟩
      · left; left
        have hna : ¬Ample c := hcore.2.2.2.2.2.2
        refine ⟨hinf, hcore, hnr, hth, hsub, hpot, hsync, hpp, hsb, hres, hgui, hnest, hleap, hng,
          hdeep, hearly, hsp_arc, hrun, hcirc, hrate, fun k A δ C₀ hA hδ hC₀ ↦ ?_,
          htrans, hib, hsp⟩
        obtain ⟨B, hB, hFail⟩ :=
          deep_barrier_forces_distortion_and_value_failure_of_not_ample (k := k) hA hδ le_rfl hC₀
        refine ⟨B, hB, ?_⟩
        filter_upwards [hFail hinf.exceptional_mem.2 hna] with n hFn
        intro hD hDyn R q hqk hval
        obtain ⟨h1, _, h3⟩ := hFn hD hDyn q hqk hval
        exact ⟨h1, h3⟩

end
end MandelbrotArea.Periods
