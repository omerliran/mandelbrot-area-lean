module

public import MandelbrotArea.Split
public import MandelbrotArea.SurgeryThin
public import MandelbrotArea.QuadTransferZeroFreeCauchyBridge
public import MandelbrotArea.QuadTransferClearDiskWindowRigidityBridge

/-!
# Maximal-Disk Zero-Free Cauchy–Harnack Collapse on Periods.hidden

Pass 123 advances the original proof attack on volume {c : ℂ | Renorm.InfiniteReturns c} = 0
by attacking the remaining interior component Periods.hidden ∩ InfiniteReturns directly:

1. hidden_maximal_ball_subset_hidden_and_zero_free:
   For every c ∈ Periods.hidden, letting R₀ := Metric.infDist c Mᶜ, we have 0 < R₀,
   ball c R₀ ⊆ Periods.hidden (via Surgery.Terminal.hidden + Split.hidden_eq), every
   w ∈ ball c R₀ is zero-free and bounded by 2 for every critical n (n : ℕ), and
   no hyperbolic center lies inside ball c R₀ (R₀ ≤ dist c (central U).val).
2. hidden_zero_free_cauchy_harnack_deriv_bound:
   Applies the self-contained zero-free Cauchy–Harnack theorem (zero_free_ball_deriv_sq_le,
   Pass 29) on the full maximal disk ball c R₀ (and every sub-disk ball w (R₀ - dist c w)
   for w ∈ ball c R₀) to get the explicit global bound
   ‖deriv (critical n) w‖ ≤ (Real.sqrt 176 / (R₀ - dist c w)) * Real.sqrt ‖critical n w‖.
3. hidden_deriv_critical_succ_three_halves_bound:
   Strictly sharpens the O(‖critical n c‖) linear derivative pinch on interior M to the
   super-linear 3/2-power bound
   ‖deriv (critical (n + 1)) c - 1‖ ≤ (2 * Real.sqrt 176 / R₀) * (‖critical n c‖ * Real.sqrt ‖critical n c‖)
   for every c ∈ Periods.hidden and every n : ℕ.
4. hidden_sqrt_critical_lipschitz_and_harnack_sandwich:
   Integrating the differential inequality |d/dt √‖critical n (c + t(w-c))‖| ≤ (√176 / R₀) * ‖w - c‖
   along [0, 1] yields the explicit Montel-free, logarithm-free √-Lipschitz Harnack sandwich on
   closedBall c (R₀ / 2):
   |√‖critical n w‖ - √‖critical n c‖| ≤ (√176 / R₀) * dist c w,
   hence ‖critical n w‖ ≤ (√‖critical n c‖ + (√176 / R₀) * dist c w) ^ 2, and on the deep-return
   disk dist c w ≤ (R₀ / (2 * √176)) * √‖critical n c‖ (within closedBall c (R₀ / 2)),
   (1 / 4) * ‖critical n c‖ ≤ ‖critical n w‖ ≤ (9 / 4) * ‖critical n c‖.
5. hidden_infiniteReturns_deep_return_collapse_and_sphere_lock:
   Combines Theorems 1–4 with Pass 121 on Periods.hidden ∩ coreExceptional ∩ InfiniteReturns:
   along EVERY deep-return sequence critical (n_k) c → 0, simultaneously
   deriv (critical (n_k)) c → 0 (at rate O(√‖critical (n_k) c‖)),
   deriv (critical (n_k + 1)) c → 1 (at rate O(‖critical (n_k) c‖^(3/2))),
   the explicit √-Lipschitz disk bound holds on closedBall c (R₀ / 2), AND
   ClearDiskDoublingTwin c ∨ DropTwin c holds with twin hyperbolic centers accumulating on
   sphere c R₀ with jac → ∞ and score → ∞.
-/

open Filter Set Metric Topology MeasureTheory
open MandelbrotArea.Periods.QuadTransferPersistentPairsSurgeryEightfoldBridge
open MandelbrotArea.QuadTransferPersistentPairsSubregimeFourfoldBridge
open MandelbrotArea.QuadTransferClearDiskDoublingCollapseBridge
open MandelbrotArea.QuadTransferClearDiskWindowRigidityBridge

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Visits Ramified Ramified.Landing

private lemma three_not_mem_M_hidden : (3 : ℂ) ∉ M := by
  intro hM
  have h0 : ‖critical 0 (3 : ℂ)‖ ≤ 2 := critical_bound hM 0
  have hc0 : critical 0 (3 : ℂ) = (3 : ℂ) := rfl
  rw [hc0] at h0
  norm_num at h0

private lemma infDist_Mc_pos_of_hidden {c : ℂ} (hh : c ∈ Periods.hidden) :
    0 < Metric.infDist c Mᶜ := by
  have hint : c ∈ interior M := hh.1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hne : (Mᶜ : Set ℂ).Nonempty := ⟨3, three_not_mem_M_hidden⟩
  have hle : r ≤ Metric.infDist c Mᶜ := by
    rw [Metric.le_infDist hne]
    intro y hy
    by_contra hlt
    push Not at hlt
    exact hy (hball (by simpa [Metric.mem_ball, dist_comm] using hlt))
  linarith

private lemma ball_infDist_subset_M_of_hidden {c : ℂ} :
    ball c (Metric.infDist c Mᶜ) ⊆ M := by
  intro w hw
  by_contra hwM
  have hle : Metric.infDist c Mᶜ ≤ dist c w := Metric.infDist_le_dist_of_mem hwM
  have hlt : dist w c < Metric.infDist c Mᶜ := Metric.mem_ball.mp hw
  rw [dist_comm] at hlt
  linarith

private lemma critical_ne_zero_of_not_attracting {w : ℂ} (hw : w ∉ attracting) (n : ℕ) :
    critical n w ≠ 0 := by
  intro h0
  exact hw (centers_subset ⟨n, h0⟩)

/-- Original Theorem 1 (Maximal-disk zero-free & center-free lock on Periods.hidden):
For every c ∈ Periods.hidden with maximal radius R₀ := Metric.infDist c Mᶜ, we have
0 < R₀, the entire maximal disk ball c R₀ lies inside Periods.hidden, every critical n
(n : ℕ) is zero-free and bounded by 2 on ball c R₀, and no hyperbolic component center
lies inside ball c R₀. -/
public theorem hidden_maximal_ball_subset_hidden_and_zero_free
    {c : ℂ} (hh : c ∈ Periods.hidden) :
    0 < Metric.infDist c Mᶜ ∧
    ball c (Metric.infDist c Mᶜ) ⊆ Periods.hidden ∧
    (∀ w ∈ ball c (Metric.infDist c Mᶜ), ∀ n : ℕ, critical n w ≠ 0 ∧ ‖critical n w‖ ≤ 2) ∧
    (∀ U : ↑components, Metric.infDist c Mᶜ ≤ dist c (central U).val) := by
  have hR₀ : 0 < Metric.infDist c Mᶜ := infDist_Mc_pos_of_hidden hh
  have hballM : ball c (Metric.infDist c Mᶜ) ⊆ M := ball_infDist_subset_M_of_hidden
  have hc_not_att : c ∉ attracting := by
    intro hatt
    exact hh.2 (subset_closure hatt)
  have hball_hidden : ball c (Metric.infDist c Mᶜ) ⊆ Periods.hidden := by
    rw [hidden_eq]
    exact Surgery.Terminal.hidden hballM hR₀ hc_not_att
  refine ⟨hR₀, hball_hidden, ?_, ?_⟩
  · intro w hw n
    have hw_hidden : w ∈ Periods.hidden := hball_hidden hw
    have hw_not_att : w ∉ attracting := fun hatt => hw_hidden.2 (subset_closure hatt)
    exact ⟨critical_ne_zero_of_not_attracting hw_not_att n, critical_bound (hballM hw) n⟩
  · intro U
    by_contra hlt
    push Not at hlt
    have hmem : (central U).val ∈ ball c (Metric.infDist c Mᶜ) := by
      rw [Metric.mem_ball, dist_comm]
      exact hlt
    have hhidden_u : (central U).val ∈ Periods.hidden := hball_hidden hmem
    exact hhidden_u.2 (subset_closure (centers_subset (central U).property))

/-- Original Theorem 2 (Global zero-free Cauchy–Harnack derivative bound on Periods.hidden):
For every c ∈ Periods.hidden (R₀ := Metric.infDist c Mᶜ), every n : ℕ, and every
w ∈ ball c R₀,
(‖deriv (critical n) w‖ * (R₀ - dist c w)) ^ 2 ≤ 176 * ‖critical n w‖,
and hence
‖deriv (critical n) w‖ ≤ (Real.sqrt 176 / (R₀ - dist c w)) * Real.sqrt ‖critical n w‖.
In particular, at w = c,
‖deriv (critical n) c‖ ≤ (Real.sqrt 176 / R₀) * Real.sqrt ‖critical n c‖. -/
public theorem hidden_zero_free_cauchy_harnack_deriv_bound
    {c : ℂ} (hh : c ∈ Periods.hidden) (n : ℕ) :
    (‖deriv (critical n) c‖ * Metric.infDist c Mᶜ) ^ 2 ≤ 176 * ‖critical n c‖ ∧
    ‖deriv (critical n) c‖ ≤
      (Real.sqrt 176 / Metric.infDist c Mᶜ) * Real.sqrt ‖critical n c‖ ∧
    ∀ w ∈ ball c (Metric.infDist c Mᶜ),
      (‖deriv (critical n) w‖ * (Metric.infDist c Mᶜ - dist c w)) ^ 2 ≤ 176 * ‖critical n w‖ ∧
      ‖deriv (critical n) w‖ ≤
        (Real.sqrt 176 / (Metric.infDist c Mᶜ - dist c w)) * Real.sqrt ‖critical n w‖ := by
  obtain ⟨hR₀, _, hfree_bd, _⟩ := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hpoint : ∀ w ∈ ball c (Metric.infDist c Mᶜ),
      (‖deriv (critical n) w‖ * (Metric.infDist c Mᶜ - dist c w)) ^ 2 ≤ 176 * ‖critical n w‖ ∧
      ‖deriv (critical n) w‖ ≤
        (Real.sqrt 176 / (Metric.infDist c Mᶜ - dist c w)) * Real.sqrt ‖critical n w‖ := by
    intro w hw
    have hr : 0 < Metric.infDist c Mᶜ - dist c w := by
      have hlt : dist w c < Metric.infDist c Mᶜ := Metric.mem_ball.mp hw
      rw [dist_comm] at hlt
      linarith
    have hsub : ball w (Metric.infDist c Mᶜ - dist c w) ⊆ ball c (Metric.infDist c Mᶜ) := by
      intro z hz
      rw [Metric.mem_ball] at hz ⊢
      calc dist z c ≤ dist z w + dist w c := dist_triangle z w c
        _ = dist z w + dist c w := by rw [dist_comm w c]
        _ < (Metric.infDist c Mᶜ - dist c w) + dist c w := by linarith
        _ = Metric.infDist c Mᶜ := by ring
    have hsq0 := zero_free_ball_deriv_sq_le (critical_entire n) hr (by norm_num : (0 : ℝ) < 2)
      (fun z hz => (hfree_bd z (hsub hz) n).1)
      (fun z hz => (hfree_bd z (hsub hz) n).2)
    have hsq : (‖deriv (critical n) w‖ * (Metric.infDist c Mᶜ - dist c w)) ^ 2 ≤
        176 * ‖critical n w‖ := by
      linarith
    refine ⟨hsq, ?_⟩
    have hprod_nn : 0 ≤ ‖deriv (critical n) w‖ * (Metric.infDist c Mᶜ - dist c w) := by positivity
    have hsqrt : ‖deriv (critical n) w‖ * (Metric.infDist c Mᶜ - dist c w) ≤
        Real.sqrt 176 * Real.sqrt ‖critical n w‖ := by
      calc ‖deriv (critical n) w‖ * (Metric.infDist c Mᶜ - dist c w)
          = Real.sqrt ((‖deriv (critical n) w‖ * (Metric.infDist c Mᶜ - dist c w)) ^ 2) :=
            (Real.sqrt_sq hprod_nn).symm
        _ ≤ Real.sqrt (176 * ‖critical n w‖) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 176 * Real.sqrt ‖critical n w‖ := Real.sqrt_mul (by norm_num) _
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    exact hsqrt
  have hc_mem : c ∈ ball c (Metric.infDist c Mᶜ) := mem_ball_self hR₀
  have hc := hpoint c hc_mem
  simp only [dist_self, sub_zero] at hc
  exact ⟨hc.1, hc.2, hpoint⟩

/-- Original Theorem 3 (Super-linear 3/2-power derivative convergence on Periods.hidden):
For every c ∈ Periods.hidden (R₀ := Metric.infDist c Mᶜ) and every n : ℕ,
‖deriv (critical (n + 1)) c - 1‖ ≤ (2 * Real.sqrt 176 / R₀) * (‖critical n c‖ * Real.sqrt ‖critical n c‖).
This strictly sharpens the O(‖critical n c‖) linear bound from interior_cap to O(‖critical n c‖^(3/2)). -/
public theorem hidden_deriv_critical_succ_three_halves_bound
    {c : ℂ} (hh : c ∈ Periods.hidden) (n : ℕ) :
    ‖deriv (critical (n + 1)) c - 1‖ ≤
      (2 * Real.sqrt 176 / Metric.infDist c Mᶜ) *
        (‖critical n c‖ * Real.sqrt ‖critical n c‖) := by
  have hderiv := (hidden_zero_free_cauchy_harnack_deriv_bound hh n).2.1
  have hsub : deriv (critical (n + 1)) c - 1 = 2 * critical n c * deriv (critical n) c := by
    rw [param_succ c n]
    ring
  rw [hsub, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖critical n c‖ * ‖deriv (critical n) c‖
      ≤ 2 * ‖critical n c‖ *
          ((Real.sqrt 176 / Metric.infDist c Mᶜ) * Real.sqrt ‖critical n c‖) :=
        mul_le_mul_of_nonneg_left hderiv (by positivity)
    _ = (2 * Real.sqrt 176 / Metric.infDist c Mᶜ) *
          (‖critical n c‖ * Real.sqrt ‖critical n c‖) := by ring

/-- Original Theorem 4 (Explicit √-Lipschitz Harnack sandwich on closedBall c (R₀ / 2)):
For every c ∈ Periods.hidden (R₀ := Metric.infDist c Mᶜ), every n : ℕ, and every
w ∈ closedBall c (R₀ / 2):
1. |Real.sqrt ‖critical n w‖ - Real.sqrt ‖critical n c‖| ≤ (Real.sqrt 176 / R₀) * dist c w.
2. ‖critical n w‖ ≤ (Real.sqrt ‖critical n c‖ + (Real.sqrt 176 / R₀) * dist c w) ^ 2.
3. Whenever additionally dist c w ≤ (R₀ / (2 * Real.sqrt 176)) * Real.sqrt ‖critical n c‖,
   (1 / 4) * ‖critical n c‖ ≤ ‖critical n w‖ ∧ ‖critical n w‖ ≤ (9 / 4) * ‖critical n c‖. -/
public theorem hidden_sqrt_critical_lipschitz_and_harnack_sandwich
    {c : ℂ} (hh : c ∈ Periods.hidden) (n : ℕ) {w : ℂ}
    (hw : w ∈ closedBall c (Metric.infDist c Mᶜ / 2)) :
    |Real.sqrt ‖critical n w‖ - Real.sqrt ‖critical n c‖| ≤
      (Real.sqrt 176 / Metric.infDist c Mᶜ) * dist c w ∧
    ‖critical n w‖ ≤
      (Real.sqrt ‖critical n c‖ + (Real.sqrt 176 / Metric.infDist c Mᶜ) * dist c w) ^ 2 ∧
    (dist c w ≤ (Metric.infDist c Mᶜ / (2 * Real.sqrt 176)) * Real.sqrt ‖critical n c‖ →
      (1 / 4) * ‖critical n c‖ ≤ ‖critical n w‖ ∧
      ‖critical n w‖ ≤ (9 / 4) * ‖critical n c‖) := by
  set R₀ := Metric.infDist c Mᶜ
  obtain ⟨hR₀, _, hfree_bd, _⟩ := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hpoint := (hidden_zero_free_cauchy_harnack_deriv_bound hh n).2.2
  let γ : ℝ → ℂ := fun t => c + (t : ℂ) * (w - c)
  let u : ℝ → ℂ := fun t => critical n (γ t)
  let φ : ℝ → ℝ := fun t => (u t).re ^ 2 + (u t).im ^ 2
  let g : ℝ → ℝ := fun t => Real.sqrt (Real.sqrt (φ t))
  have hφ_eq : ∀ t : ℝ, φ t = ‖u t‖ ^ 2 := fun t => by
    dsimp only [φ]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hg_eq : ∀ t : ℝ, g t = Real.sqrt ‖u t‖ := fun t => by
    dsimp only [g]
    rw [hφ_eq t, Real.sqrt_sq (norm_nonneg _)]
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball c R₀ ∧ R₀ / 2 ≤ R₀ - dist c (γ t) := by
    intro t ht
    have hdist_γ : dist c (γ t) = t * dist c w := by
      dsimp only [γ]
      rw [dist_eq_norm, show c - (c + (t : ℂ) * (w - c)) = -((t : ℂ) * (w - c)) by ring,
        norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1,
        ← dist_eq_norm, dist_comm]
    have hdw : dist c w ≤ R₀ / 2 := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hw
    have hdγ_le : dist c (γ t) ≤ R₀ / 2 := by
      rw [hdist_γ]
      calc t * dist c w ≤ 1 * dist c w := mul_le_mul_of_nonneg_right ht.2 dist_nonneg
        _ = dist c w := one_mul _
        _ ≤ R₀ / 2 := hdw
    refine ⟨?_, by linarith⟩
    rw [Metric.mem_ball, dist_comm]
    linarith
  have hderiv_g : ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ g' : ℝ, HasDerivAt g g' t ∧ ‖g'‖ ≤ (Real.sqrt 176 / R₀) * dist c w := by
    intro t ht
    obtain ⟨hγ_ball, hR_half⟩ := hγ_mem t ht
    have hu_ne : u t ≠ 0 := (hfree_bd (γ t) hγ_ball n).1
    have hnorm_pos : 0 < ‖u t‖ := norm_pos_iff.mpr hu_ne
    have hφ_pos : 0 < φ t := by rw [hφ_eq t]; positivity
    have hsqrtφ_pos : 0 < Real.sqrt (φ t) := Real.sqrt_pos.mpr hφ_pos
    have hγ_deriv : HasDerivAt γ (w - c) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      have h2 := h1.mul_const (w - c)
      simpa [γ] using h2.const_add c
    let u' : ℂ := deriv (critical n) (γ t) * (w - c)
    have hu_deriv : HasDerivAt u u' t :=
      ((critical_entire n).differentiableAt.hasDerivAt).comp t hγ_deriv
    have hre : HasDerivAt (fun s => (u s).re) u'.re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu_deriv
    have him : HasDerivAt (fun s => (u s).im) u'.im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu_deriv
    let φ' : ℝ := 2 * (u t).re * u'.re + 2 * (u t).im * u'.im
    have hφ_deriv : HasDerivAt φ φ' t := by
      have h1 : HasDerivAt (fun s => (u s).re ^ 2) (2 * (u t).re * u'.re) t := by
        have h1' := HasDerivAt.fun_mul hre hre
        convert h1' using 1
        · funext s; ring
        · ring
      have h2 : HasDerivAt (fun s => (u s).im ^ 2) (2 * (u t).im * u'.im) t := by
        have h2' := HasDerivAt.fun_mul him him
        convert h2' using 1
        · funext s; ring
        · ring
      exact HasDerivAt.fun_add h1 h2
    have h1_deriv : HasDerivAt (fun s => Real.sqrt (φ s)) (φ' / (2 * Real.sqrt (φ t))) t :=
      hφ_deriv.sqrt (ne_of_gt hφ_pos)
    let g' : ℝ := (φ' / (2 * Real.sqrt (φ t))) / (2 * Real.sqrt (Real.sqrt (φ t)))
    have hg_deriv : HasDerivAt g g' t :=
      h1_deriv.sqrt (ne_of_gt hsqrtφ_pos)
    refine ⟨g', hg_deriv, ?_⟩
    have hcs : |φ'| ≤ 2 * ‖u t‖ * ‖u'‖ := by
      have hsq_le : ((u t).re * u'.re + (u t).im * u'.im) ^ 2 ≤ (‖u t‖ * ‖u'‖) ^ 2 := by
        have h1 : ‖u t‖ ^ 2 = (u t).re ^ 2 + (u t).im ^ 2 := (hφ_eq t).symm
        have h2 : ‖u'‖ ^ 2 = u'.re ^ 2 + u'.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hdiff : (‖u t‖ * ‖u'‖) ^ 2 - ((u t).re * u'.re + (u t).im * u'.im) ^ 2 =
            ((u t).re * u'.im - (u t).im * u'.re) ^ 2 := by
          rw [mul_pow, h1, h2]; ring
        nlinarith [sq_nonneg ((u t).re * u'.im - (u t).im * u'.re)]
      have habs : |(u t).re * u'.re + (u t).im * u'.im| ≤ ‖u t‖ * ‖u'‖ := by
        nlinarith [sq_abs ((u t).re * u'.re + (u t).im * u'.im), mul_nonneg (norm_nonneg (u t)) (norm_nonneg u')]
      have hφ'_eq : φ' = 2 * ((u t).re * u'.re + (u t).im * u'.im) := by dsimp only [φ']; ring
      rw [hφ'_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hder_u : ‖deriv (critical n) (γ t)‖ ≤ (2 * Real.sqrt 176 / R₀) * Real.sqrt ‖u t‖ := by
      have hpt := (hpoint (γ t) hγ_ball).2
      have hinv : Real.sqrt 176 / (R₀ - dist c (γ t)) ≤ 2 * Real.sqrt 176 / R₀ := by
        have h1 : Real.sqrt 176 / (R₀ - dist c (γ t)) ≤ Real.sqrt 176 / (R₀ / 2) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by linarith) hR_half
        calc Real.sqrt 176 / (R₀ - dist c (γ t)) ≤ Real.sqrt 176 / (R₀ / 2) := h1
          _ = 2 * Real.sqrt 176 / R₀ := by ring
      exact hpt.trans (mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _))
    have hu'_le : ‖u'‖ ≤ (2 * Real.sqrt 176 / R₀) * Real.sqrt ‖u t‖ * dist c w := by
      dsimp only [u']
      rw [norm_mul, show ‖w - c‖ = dist c w by rw [← dist_eq_norm, dist_comm]]
      exact mul_le_mul_of_nonneg_right hder_u dist_nonneg
    have hden_pos : 0 < 4 * ‖u t‖ * Real.sqrt ‖u t‖ := by positivity
    have hg'_abs : ‖g'‖ = |φ'| / (4 * ‖u t‖ * Real.sqrt ‖u t‖) := by
      rw [Real.norm_eq_abs]
      dsimp only [g']
      rw [hφ_eq t, Real.sqrt_sq (norm_nonneg _), abs_div, abs_div,
        abs_of_pos (by positivity : 0 < 2 * ‖u t‖),
        abs_of_pos (by positivity : 0 < 2 * Real.sqrt ‖u t‖), div_div]
      ring
    rw [hg'_abs, div_le_iff₀ hden_pos]
    calc |φ'| ≤ 2 * ‖u t‖ * ‖u'‖ := hcs
      _ ≤ 2 * ‖u t‖ * ((2 * Real.sqrt 176 / R₀) * Real.sqrt ‖u t‖ * dist c w) :=
        mul_le_mul_of_nonneg_left hu'_le (by positivity)
      _ = (Real.sqrt 176 / R₀) * dist c w * (4 * ‖u t‖ * Real.sqrt ‖u t‖) := by ring
  have hdiff_on : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g (deriv g t) (Icc 0 1) t ∧ ‖deriv g t‖ ≤ (Real.sqrt 176 / R₀) * dist c w := by
    intro t ht
    obtain ⟨g', hg', hbd⟩ := hderiv_g t ht
    have hdg : deriv g t = g' := hg'.deriv
    rw [hdg]
    exact ⟨hg'.hasDerivWithinAt, hbd⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := deriv g) (s := Icc (0 : ℝ) 1)
    (fun t ht => (hdiff_on t ht).1)
    (fun t ht => (hdiff_on t ht).2)
    (convex_Icc 0 1)
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
  have hg1 : g 1 = Real.sqrt ‖critical n w‖ := by
    rw [hg_eq 1]; dsimp only [u, γ]; simp
  have hg0 : g 0 = Real.sqrt ‖critical n c‖ := by
    rw [hg_eq 0]; dsimp only [u, γ]; simp
  have hlip : |Real.sqrt ‖critical n w‖ - Real.sqrt ‖critical n c‖| ≤
      (Real.sqrt 176 / R₀) * dist c w := by
    rw [← hg1, ← hg0, ← Real.norm_eq_abs]
    simpa using hmvt
  refine ⟨hlip, ?_, ?_⟩
  · have hle : Real.sqrt ‖critical n w‖ ≤
        Real.sqrt ‖critical n c‖ + (Real.sqrt 176 / R₀) * dist c w := by
      linarith [(abs_le.mp hlip).2]
    calc ‖critical n w‖ = (Real.sqrt ‖critical n w‖) ^ 2 := (Real.sq_sqrt (norm_nonneg _)).symm
      _ ≤ (Real.sqrt ‖critical n c‖ + (Real.sqrt 176 / R₀) * dist c w) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  · intro hsmall
    have hsqrt176_ne : Real.sqrt 176 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hR₀_ne : R₀ ≠ 0 := ne_of_gt hR₀
    have hstep : (Real.sqrt 176 / R₀) * dist c w ≤ (1 / 2) * Real.sqrt ‖critical n c‖ := by
      calc (Real.sqrt 176 / R₀) * dist c w
          ≤ (Real.sqrt 176 / R₀) * ((R₀ / (2 * Real.sqrt 176)) * Real.sqrt ‖critical n c‖) :=
            mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = (1 / 2) * Real.sqrt ‖critical n c‖ := by
            field_simp [hsqrt176_ne, hR₀_ne]
    have hlow : (1 / 2) * Real.sqrt ‖critical n c‖ ≤ Real.sqrt ‖critical n w‖ := by
      linarith [(abs_le.mp hlip).1]
    have hhigh : Real.sqrt ‖critical n w‖ ≤ (3 / 2) * Real.sqrt ‖critical n c‖ := by
      linarith [(abs_le.mp hlip).2]
    constructor
    · calc (1 / 4) * ‖critical n c‖
          = ((1 / 2) * Real.sqrt ‖critical n c‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]; ring
        _ ≤ (Real.sqrt ‖critical n w‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlow 2
        _ = ‖critical n w‖ := Real.sq_sqrt (norm_nonneg _)
    · calc ‖critical n w‖ = (Real.sqrt ‖critical n w‖) ^ 2 := (Real.sq_sqrt (norm_nonneg _)).symm
        _ ≤ ((3 / 2) * Real.sqrt ‖critical n c‖) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hhigh 2
        _ = (9 / 4) * ‖critical n c‖ := by
          rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]; ring

/-- Original Theorem 5 (Universal deep-return Cauchy–Harnack collapse & sphere lock on Periods.hidden):
For every c ∈ Periods.hidden ∩ coreExceptional with InfiniteReturns c,
letting R₀ := Metric.infDist c Mᶜ:
1. 0 < R₀ and ball c R₀ ⊆ Periods.hidden.
2. Along EVERY sequence n : ℕ → ℕ with critical (n k) c → 0:
   - deriv (critical (n k)) c → 0 (at rate O(√‖critical (n k) c‖)),
   - deriv (critical (n k + 1)) c → 1 (at rate O(‖critical (n k) c‖^(3/2))),
   - for every w ∈ closedBall c (R₀ / 2),
     ‖critical (n k) w‖ ≤ (Real.sqrt ‖critical (n k) c‖ + (Real.sqrt 176 / R₀) * dist c w) ^ 2.
3. ClearDiskDoublingTwin c ∨ DropTwin c holds, and there exist twin hyperbolic components
   accumulating on sphere c R₀ = frontier (ball c R₀) with jac → ∞ and score → ∞. -/
public theorem hidden_infiniteReturns_deep_return_collapse_and_sphere_lock
    {c : ℂ} (hinf : InfiniteReturns c) (hcore : c ∈ coreExceptional)
    (hh : c ∈ Periods.hidden) :
    let R₀ := Metric.infDist c Mᶜ
    0 < R₀ ∧
    ball c R₀ ⊆ Periods.hidden ∧
    (∀ n : ℕ → ℕ, Tendsto (fun k => critical (n k) c) atTop (𝓝 0) →
      Tendsto (fun k => deriv (critical (n k)) c) atTop (𝓝 0) ∧
      Tendsto (fun k => deriv (critical (n k + 1)) c) atTop (𝓝 1) ∧
      ∀ k, ∀ w ∈ closedBall c (R₀ / 2),
        ‖critical (n k) w‖ ≤
          (Real.sqrt ‖critical (n k) c‖ + (Real.sqrt 176 / R₀) * dist c w) ^ 2) ∧
    (ClearDiskDoublingTwin c ∨ DropTwin c) ∧
    ∃ (w : ℂ) (H G : ℕ → ↑components),
      w ∈ sphere c R₀ ∧
      Tendsto (fun k => (central (H k)).val) atTop (𝓝 w) ∧
      Tendsto (fun k => (central (G k)).val) atTop (𝓝 w) ∧
      Tendsto (fun k => jac (H k)) atTop atTop ∧
      Tendsto (fun k => score c (H k)) atTop atTop := by
  dsimp only
  set R₀ := Metric.infDist c Mᶜ
  obtain ⟨hR₀, hball_hidden, _, _⟩ := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hseq : ∀ n : ℕ → ℕ, Tendsto (fun k => critical (n k) c) atTop (𝓝 0) →
      Tendsto (fun k => deriv (critical (n k)) c) atTop (𝓝 0) ∧
      Tendsto (fun k => deriv (critical (n k + 1)) c) atTop (𝓝 1) ∧
      ∀ k, ∀ w ∈ closedBall c (R₀ / 2),
        ‖critical (n k) w‖ ≤
          (Real.sqrt ‖critical (n k) c‖ + (Real.sqrt 176 / R₀) * dist c w) ^ 2 := by
    intro n hcrit_zero
    have hcrit_norm_zero : Tendsto (fun k => ‖critical (n k) c‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hcrit_zero
    have hsqrt_zero : Tendsto (fun k => Real.sqrt ‖critical (n k) c‖) atTop (𝓝 0) := by
      have hcomp : Tendsto (Real.sqrt ∘ fun k => ‖critical (n k) c‖) atTop (𝓝 0) := by
        simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hcrit_norm_zero
      exact hcomp
    have hderiv_zero : Tendsto (fun k => deriv (critical (n k)) c) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (fun k => norm_nonneg _)
        (fun k => (hidden_zero_free_cauchy_harnack_deriv_bound hh (n k)).2.1) ?_
      simpa [mul_zero] using hsqrt_zero.const_mul (Real.sqrt 176 / R₀)
    have hderiv_succ_one : Tendsto (fun k => deriv (critical (n k + 1)) c) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun k => norm_nonneg _)
        (fun k => hidden_deriv_critical_succ_three_halves_bound hh (n k)) ?_
      have hprod : Tendsto (fun k => ‖critical (n k) c‖ * Real.sqrt ‖critical (n k) c‖) atTop (𝓝 0) := by
        simpa [mul_zero] using hcrit_norm_zero.mul hsqrt_zero
      simpa [mul_zero] using hprod.const_mul (2 * Real.sqrt 176 / R₀)
    have hdisk : ∀ k, ∀ w ∈ closedBall c (R₀ / 2),
        ‖critical (n k) w‖ ≤
          (Real.sqrt ‖critical (n k) c‖ + (Real.sqrt 176 / R₀) * dist c w) ^ 2 :=
      fun k w hw => (hidden_sqrt_critical_lipschitz_and_harnack_sandwich hh (n k) hw).2.1
    exact ⟨hderiv_zero, hderiv_succ_one, hdisk⟩
  have hlock := hidden_clearDiskDoubling_and_dropTwin_sphere_scale_lock hinf hcore hh
  obtain ⟨_, _, _, hsub, w, hw_sph, H, G, hH_tend, hG_tend, _, _, hscore, _, hjac, _⟩ := hlock
  exact ⟨hR₀, hball_hidden, hseq, hsub, ⟨w, H, G, hw_sph, hH_tend, hG_tend, hjac, hscore⟩⟩

end
end MandelbrotArea.Periods
