module

public import KB.RateBase

/-!
# One observer for every finite radius

Weight each observation by the inverse square of its distance to the
marks. For fixed target `w`, the observers that can see `w` lie in a disk
of radius `R² d(w)` and have `d(z) ≥ d(w)/(R+1)`. Fubini therefore bounds
the integral of each weighted observation independently of the marks.
A geometric allocation over the radii selects a common observer.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function Metric
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Kurik.Rate

/-- A window in the original coordinates, away from the marked set. -/
def observerWindow (E : Set ℂ) (R : ℕ) (z : ℂ) : Set ℂ :=
  {w | dist w z ≤ R * infDist z E ∧ infDist z E ≤ R * infDist w E}

lemma measurableSet_observerWindow (E : Set ℂ) (R : ℕ) (z : ℂ) :
    MeasurableSet (observerWindow E R z) := by
  unfold observerWindow
  exact ((isClosed_le (continuous_id.dist continuous_const) continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul (continuous_infDist_pt E)))).measurableSet

private def allowance (R : ℕ) : ℝ :=
  (R : ℝ) ^ 4 * π * (R + 1 : ℝ) ^ 2 + 1

private theorem allowance_pos (R : ℕ) : 0 < allowance R := by
  unfold allowance
  positivity

/-- A universal constant. It has no dependence on the geometry or the densities. -/
def observerConstant (R : ℕ) : ℝ :=
  16 * 2 ^ R * ((R : ℝ) ^ 4 * π * (R + 1 : ℝ) ^ 2 + 1)

theorem observerConstant_pos (R : ℕ) : 0 < observerConstant R :=
  mul_pos (by positivity) (allowance_pos R)

private def incidence (E : Set ℂ) (R : ℕ) : Set (ℂ × ℂ) :=
  {p | p.2 ∈ observerWindow E R p.1}

private def weight (E : Set ℂ) (R : ℕ) : ℂ × ℂ → ℝ :=
  (incidence E R).indicator fun p => (infDist p.1 E ^ 2)⁻¹

private lemma weight_measurable (E : Set ℂ) (R : ℕ) : Measurable (weight E R) := by
  have h : MeasurableSet (incidence E R) := by
    unfold incidence observerWindow
    exact ((isClosed_le (continuous_snd.dist continuous_fst)
      (continuous_const.mul ((continuous_infDist_pt E).comp continuous_fst))).inter
      (isClosed_le ((continuous_infDist_pt E).comp continuous_fst)
      (continuous_const.mul ((continuous_infDist_pt E).comp continuous_snd)))).measurableSet
  exact (((continuous_infDist_pt E).comp continuous_fst).pow 2).measurable.inv.indicator h

private lemma weight_nonneg (E : Set ℂ) (R : ℕ) (p : ℂ × ℂ) :
    0 ≤ weight E R p :=
  indicator_nonneg (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) p

private lemma weight_le (E : Set ℂ) (R : ℕ) (w z : ℂ) :
    weight E R (z, w) ≤ (closedBall w ((R : ℝ)^2 * infDist w E)).indicator
      (fun _ => ((R + 1 : ℝ) / infDist w E)^2) z := by
  have hr : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  by_cases hw : (z, w) ∈ incidence E R
  · rw [weight, indicator_of_mem hw]
    obtain ⟨h₁, h₂⟩ : dist w z ≤ R * infDist z E ∧ infDist z E ≤ R * infDist w E := hw
    have hz : z ∈ closedBall w ((R : ℝ)^2 * infDist w E) := by
      rw [mem_closedBall, dist_comm, sq, mul_assoc]
      exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hr)
    rw [indicator_of_mem hz]
    change (infDist z E ^ 2)⁻¹ ≤ _
    rcases (infDist_nonneg (x := w) (s := E)).eq_or_lt with h | h
    · rw [← h, mul_zero] at h₂
      rw [le_antisymm h₂ infDist_nonneg, zero_pow (by decide), inv_zero]
      exact sq_nonneg _
    have hd : infDist w E ≤ (R + 1 : ℝ) * infDist z E := by
      rw [add_mul, one_mul, add_comm]
      exact infDist_le_infDist_add_dist.trans (add_le_add_right h₁ _)
    have hp : 0 < infDist z E := pos_of_mul_pos_right (h.trans_le hd) (by positivity)
    rw [← inv_pow, inv_eq_one_div]
    exact pow_le_pow_left₀ (by positivity)
      ((div_le_div_iff₀ hp h).2 (by simpa only [one_mul] using hd)) 2
  · rw [weight, indicator_of_notMem hw]
    exact indicator_nonneg (fun _ _ => sq_nonneg _) z

private theorem integral_weight (E : Set ℂ) (R : ℕ) (w : ℂ) :
    Integrable (fun z => weight E R (z, w)) ∧
    (∫ z : ℂ, weight E R (z, w)) ≤ allowance R := by
  let B := closedBall w ((R : ℝ)^2 * infDist w E)
  let c := ((R + 1 : ℝ) / infDist w E)^2
  have hB : MeasurableSet B := measurableSet_closedBall
  have hi : Integrable (B.indicator fun _ => c) := by
    rw [integrable_indicator_iff hB]
    exact integrableOn_const (measure_closedBall_lt_top.ne)
  have hw : Integrable (fun z => weight E R (z, w)) := by
    refine hi.mono' ((weight_measurable E R).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (weight_nonneg E R (z, w))]
    exact weight_le E R w z
  refine ⟨hw, (integral_mono hw hi (weight_le E R w)).trans ?_⟩
  rw [integral_indicator hB, setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_closedBall,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) infDist_nonneg),
    ENNReal.coe_toReal, NNReal.coe_real_pi]
  unfold c
  by_cases h : infDist w E = 0
  · simpa only [h, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] using
      (allowance_pos R).le
  · calc
      _ = (R : ℝ)^4 * π * (R + 1 : ℝ)^2 := by field_simp
      _ ≤ allowance R := le_add_of_nonneg_right (by norm_num)


private def observation (E : Set ℂ) (G : ℂ → ℝ) (R : ℕ) (z : ℂ) : ℝ :=
  (infDist z E ^ 2)⁻¹ * ∫ w in observerWindow E R z, G w

private theorem observation_nonneg (E : Set ℂ) {G : ℂ → ℝ}
    (hG : ∀ w, 0 ≤ G w) (R : ℕ) (z : ℂ) : 0 ≤ observation E G R z :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (integral_nonneg hG)

/-- Fubini estimate. The density need only be integrable and nonnegative. -/
private theorem integral_observation (E : Set ℂ) {G : ℂ → ℝ} (hi : Integrable G)
    (hG : ∀ w, 0 ≤ G w) (R : ℕ) :
    Integrable (observation E G R) ∧
    (∫ z, observation E G R z) ≤ allowance R * ∫ w, G w := by
  let F : ℂ × ℂ → ℝ := fun p => weight E R p * G p.2
  have hm : AEStronglyMeasurable F (volume.prod volume) :=
    (weight_measurable E R).aestronglyMeasurable.mul hi.aestronglyMeasurable.comp_snd
  have h₀ (p : ℂ × ℂ) : 0 ≤ F p := mul_nonneg (weight_nonneg E R p) (hG p.2)
  have h₁ (w : ℂ) : (∫ z, F (z, w)) ≤ allowance R * G w := by
    change (∫ z, weight E R (z, w) * G w) ≤ _
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (integral_weight E R w).2 (hG w)
  have hF : Integrable F (volume.prod volume) := by
    apply (integrable_prod_iff' hm).2
    constructor
    · exact ae_of_all _ fun w => (integral_weight E R w).1.mul_const (G w)
    · refine (hi.const_mul (allowance R)).mono' hm.prod_swap.norm.integral_prod_right' ?_
      filter_upwards with w
      change ‖∫ z, ‖F (z, w)‖‖ ≤ allowance R * G w
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp_rw [Real.norm_of_nonneg (h₀ _)]
      exact h₁ w
  have he : observation E G R = fun z => ∫ w, F (z, w) := by
    funext z
    rw [observation, ← integral_const_mul, ← integral_indicator (measurableSet_observerWindow E R z)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ observerWindow E R z
    · have hp : (z, w) ∈ incidence E R := hw
      simp only [F, weight, indicator_of_mem hw, indicator_of_mem hp]
    · have hp : (z, w) ∉ incidence E R := hw
      simp only [F, weight, indicator_of_notMem hw, indicator_of_notMem hp, zero_mul]
  rw [he]
  refine ⟨hF.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun z w => F (z, w)) hF, ← integral_const_mul]
  exact integral_mono hF.integral_prod_right (hi.const_mul _) h₁


/-- Countably many tests with geometrically decreasing integral budgets. -/
private theorem select_together {g : ℂ → ℝ} {S : Set ℂ} (hS : MeasurableSet S)
    (hi : Integrable g) (hg : ∀ z, 0 ≤ g z) (hm : 1/2 ≤ ∫ z in S, g z)
    (H : ℕ → ℂ → ℝ) (h₀ : ∀ R z, 0 ≤ H R z) (h₁ : ∀ R, Integrable (H R))
    (h₂ : ∀ R, (∫ z, H R z) ≤ 2 * (1/2 : ℝ)^R) :
    ∃ z ∈ S, 0 < g z ∧ ∀ R, H R z ≤ 16 * g z := by
  let T := fun z => ∑' R, ENNReal.ofReal (H R z)
  have hT : (∫⁻ z, T z) ≤ ENNReal.ofReal 4 := by
    unfold T
    rw [lintegral_tsum (fun R => (h₁ R).aemeasurable.ennreal_ofReal)]
    calc
      _ ≤ ∑' R : ℕ, ENNReal.ofReal (2 * (1/2 : ℝ)^R) := by
        refine ENNReal.tsum_le_tsum (fun R => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (h₁ R) (ae_of_all _ (h₀ R))]
        exact ENNReal.ofReal_le_ofReal (h₂ R)
      _ = ENNReal.ofReal 4 := by
        have hp : (0 : ℝ) ≤ 1/2 := by norm_num
        have hl : (1/2 : ℝ) < 1 := by norm_num
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          ((summable_geometric_of_lt_one hp hl).mul_left 2), tsum_mul_left,
          tsum_geometric_of_lt_one hp hl]
        norm_num
  by_contra! hn
  have hpoint : ∀ᵐ z ∂volume.restrict S, ENNReal.ofReal (16 * g z) ≤ T z := by
    filter_upwards [ae_restrict_mem hS] with z hz
    rcases (hg z).eq_or_lt with he|hp
    · simp [← he]
    obtain ⟨R, hR⟩ := hn z hz hp
    exact (ENNReal.ofReal_le_ofReal hR.le).trans (ENNReal.le_tsum (f := fun r => ENNReal.ofReal (H r z)) R)
  have hbound : ENNReal.ofReal (16 * ∫ z in S, g z) ≤ ENNReal.ofReal 4 := by
    rw [← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal ((hi.const_mul 16).integrableOn)
        (ae_of_all _ fun z => mul_nonneg (by norm_num) (hg z))]
    exact (lintegral_mono_ae hpoint).trans ((setLIntegral_le_lintegral S T).trans hT)
  exact (not_lt.mpr hbound) ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))

/-- A single observation density with total mass at most two. -/
private theorem select_density {E S : Set ℂ} {g G : ℂ → ℝ} (hne : E.Nonempty)
    (hc : IsClosed E) (hS : MeasurableSet S) (hd : Disjoint S E)
    (hi : Integrable g) (hg : ∀ z, 0 ≤ g z) (hm : 1/2 ≤ ∫ z in S, g z)
    (hGi : Integrable G) (hG : ∀ w, 0 ≤ G w) (hGm : (∫ w, G w) ≤ 2) :
    ∃ z ∈ S, 0 < g z ∧ 0 < infDist z E ∧ ∀ R : ℕ,
      (∫ w in observerWindow E R z, G w) ≤ observerConstant R * infDist z E ^ 2 * g z := by
  let H := fun R z => observation E G R z / (2 ^ R * allowance R)
  have hp (R : ℕ) : 0 < 2 ^ R * allowance R := mul_pos (by positivity) (allowance_pos R)
  have hu := integral_observation E hGi hG
  have h₀ (R : ℕ) (z : ℂ) : 0 ≤ H R z :=
    div_nonneg (observation_nonneg E hG R z) (hp R).le
  have h₁ (R : ℕ) : Integrable (H R) := (hu R).1.div_const _
  have h₂ (R : ℕ) : (∫ z, H R z) ≤ 2 * (1/2 : ℝ)^R := by
    unfold H
    rw [integral_div, div_le_iff₀ (hp R)]
    calc
      _ ≤ allowance R * 2 :=
        (hu R).2.trans (mul_le_mul_of_nonneg_left hGm (allowance_pos R).le)
      _ = _ := by rw [one_div, inv_pow]; field_simp
  obtain ⟨z, hz, hgz, hs⟩ := select_together hS hi hg hm H h₀ h₁ h₂
  have hdz := (hc.notMem_iff_infDist_pos hne).mp (Set.disjoint_left.mp hd hz)
  refine ⟨z, hz, hgz, hdz, fun R => ?_⟩
  have h := (div_le_iff₀ (hp R)).mp (hs R)
  have h' := (inv_mul_le_iff₀ (pow_pos hdz 2)).mp h
  change _ ≤ 16 * 2 ^ R * allowance R * infDist z E ^ 2 * g z
  exact h'.trans_eq (by ring)


/-- A common observer for the mass density `g` and the initial defect `D`.
The estimates are simultaneous in the radius, including radii 0 and 1. -/
structure Observer (E : Set ℂ) (g D : ℂ → ℝ) (δ : ℝ) (z : ℂ) : Prop where
  positive : 0 < g z
  away : 0 < infDist z E
  mass_le (R : ℕ) : (∫ w in observerWindow E R z, g w) ≤
    observerConstant R * infDist z E ^ 2 * g z
  defect_le (R : ℕ) : (∫ w in observerWindow E R z, D w) ≤
    observerConstant R * infDist z E ^ 2 * g z * δ

/-- Select the observer on any good half of the mass. Any positive upper
bound on the global defect works, even when the defect vanishes. -/
theorem exists_observer_of_le {E S : Set ℂ} {g D : ℂ → ℝ} {δ : ℝ}
    (hne : E.Nonempty) (hc : IsClosed E) (hS : MeasurableSet S) (hd : Disjoint S E)
    (hi : Integrable g) (hg : ∀ z, 0 ≤ g z) (hg₁ : (∫ z, g z) ≤ 1)
    (hm : 1/2 ≤ ∫ z in S, g z)
    (hDi : Integrable D) (hD : ∀ z, 0 ≤ D z) (hDm : (∫ w, D w) ≤ δ) (hδ : 0 < δ) :
    ∃ z ∈ S, Observer E g D δ z := by
  let G := fun w => g w + δ⁻¹ * D w
  have hGi : Integrable G := hi.add (hDi.const_mul _)
  have hG (w : ℂ) : 0 ≤ G w :=
    add_nonneg (hg w) (mul_nonneg (inv_nonneg.mpr hδ.le) (hD w))
  have hGm : (∫ w, G w) ≤ 2 := by
    unfold G
    rw [integral_add hi (hDi.const_mul _), integral_const_mul]
    linarith [(inv_mul_le_one₀ hδ).mpr hDm]
  obtain ⟨z, hz, hgz, hdz, hs⟩ := select_density hne hc hS hd hi hg hm hGi hG hGm
  have h (R : ℕ) :
      (∫ w in observerWindow E R z, g w) + δ⁻¹ * (∫ w in observerWindow E R z, D w) ≤
      observerConstant R * infDist z E ^ 2 * g z := by
    have H := hs R
    unfold G at H
    rwa [integral_add hi.integrableOn (hDi.const_mul _).integrableOn, integral_const_mul] at H
  refine ⟨z, hz, hgz, hdz, fun R => ?_, fun R => ?_⟩
  · exact (le_add_of_nonneg_right
      (mul_nonneg (inv_nonneg.mpr hδ.le) (integral_nonneg hD))).trans (h R)
  · rw [mul_comm _ δ, ← inv_mul_le_iff₀ hδ]
    exact (le_add_of_nonneg_left (integral_nonneg hg)).trans (h R)

/-- The actual defect mass may be used as the bound without adding a
positive margin. For zero mass every restricted integral is already zero. -/
theorem exists_observer_exact {E S : Set ℂ} {g D : ℂ → ℝ}
    (hne : E.Nonempty) (hc : IsClosed E) (hS : MeasurableSet S) (hd : Disjoint S E)
    (hi : Integrable g) (hg : ∀ z, 0 ≤ g z) (hg₁ : (∫ z, g z) ≤ 1)
    (hm : 1/2 ≤ ∫ z in S, g z)
    (hDi : Integrable D) (hD : ∀ z, 0 ≤ D z) :
    ∃ z ∈ S, Observer E g D (∫ w, D w) z := by
  have h₀ : 0 ≤ ∫ w, D w := integral_nonneg hD
  rcases h₀.eq_or_lt with he|hp
  · obtain ⟨z, hz, o⟩ := exists_observer_of_le hne hc hS hd hi hg hg₁ hm hDi hD
      (he.ge.trans zero_le_one) zero_lt_one
    refine ⟨z, hz, o.positive, o.away, o.mass_le, fun R => ?_⟩
    have hle := setIntegral_le_integral (s := observerWindow E R z) hDi (ae_of_all _ hD)
    rw [← he, mul_zero]
    exact hle.trans he.ge
  · exact exists_observer_of_le hne hc hS hd hi hg hg₁ hm hDi hD le_rfl hp

/-- A normalized differential and an error density of mass `ε` admit a
simultaneous observer with error bound `ε + η` for every `η > 0`. -/
theorem exists_observer {E S : Set ℂ} {g D : ℂ → ℝ} {ε η : ℝ}
    (hne : E.Nonempty) (hc : IsClosed E) (hS : MeasurableSet S) (hd : Disjoint S E)
    (hi : Integrable g) (hg : ∀ z, 0 ≤ g z) (hg₁ : (∫ z, g z) = 1)
    (hm : 1/2 ≤ ∫ z in S, g z)
    (hDi : Integrable D) (hD : ∀ z, 0 ≤ D z) (hDm : (∫ w, D w) = ε) (hη : 0 < η) :
    ∃ z ∈ S, Observer E g D (ε + η) z := by
  have he : 0 ≤ ε := hDm ▸ integral_nonneg hD
  exact exists_observer_of_le hne hc hS hd hi hg hg₁.le hm hDi hD
    (hDm.le.trans (le_add_of_nonneg_right hη.le)) (add_pos_of_nonneg_of_pos he hη)


/-! ## The rescaled plane -/

open scoped Pointwise

/-- The affine map from the observer's unit coordinates to the physical plane. -/
def observerMap (E : Set ℂ) (z w : ℂ) : ℂ := z + infDist z E • w

/-- The marked set in the observer's coordinates. -/
def observerMarks (E : Set ℂ) (z : ℂ) : Set ℂ := observerMap E z ⁻¹' E

lemma observerMap_eq (E : Set ℂ) (z w : ℂ) :
    observerMap E z w = z + (infDist z E : ℂ) * w := by
  rw [observerMap, Complex.real_smul]

@[simp] lemma observerMap_zero (E : Set ℂ) (z : ℂ) : observerMap E z 0 = z := by
  simp [observerMap]

lemma observerMap_image (E K : Set ℂ) (z : ℂ) :
    observerMap E z '' K = (z + ·) '' (infDist z E • K) := by
  rw [← Set.image_smul, Set.image_image]
  rfl

lemma observerMap_bijective {E : Set ℂ} {z : ℂ} (h : 0 < infDist z E) :
    Bijective (observerMap E z) := by
  constructor
  · intro x y e
    exact smul_right_injective ℂ h.ne' (add_left_cancel e)
  · intro y
    refine ⟨(infDist z E)⁻¹ • (y - z), ?_⟩
    rw [observerMap, smul_inv_smul₀ h.ne']
    abel

lemma infDist_observerMap {E : Set ℂ} {z : ℂ} (h : 0 < infDist z E) (w : ℂ) :
    infDist (observerMap E z w) E = infDist z E * infDist w (observerMarks E z) := by
  have he : observerMap E z '' observerMarks E z = E :=
    (observerMap_bijective h).2.image_preimage E
  calc
    _ = infDist (observerMap E z w) (observerMap E z '' observerMarks E z) := by rw [he]
    _ = _ := by
      rw [observerMap_image, observerMap, infDist_image (isometry_add_left z), infDist_smul₀ h.ne',
        Real.norm_eq_abs, abs_of_pos h]

theorem infDist_zero_observerMarks {E : Set ℂ} {z : ℂ} (h : 0 < infDist z E) :
    infDist 0 (observerMarks E z) = 1 := by
  apply mul_left_cancel₀ h.ne'
  rw [← infDist_observerMap h, observerMap_zero, mul_one]

theorem observerMap_mem_window_iff {E : Set ℂ} {z : ℂ} (h : 0 < infDist z E)
    (R : ℕ) (w : ℂ) :
    observerMap E z w ∈ observerWindow E R z ↔
      ‖w‖ ≤ R ∧ 1 ≤ R * infDist w (observerMarks E z) := by
  have he : dist (observerMap E z w) z = infDist z E * ‖w‖ := by
    rw [dist_eq_norm, observerMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos h]
  change dist (observerMap E z w) z ≤ R * infDist z E ∧
    infDist z E ≤ R * infDist (observerMap E z w) E ↔ _
  rw [he, infDist_observerMap h, mul_comm (R : ℝ) (infDist z E),
    mul_le_mul_iff_right₀ h, mul_left_comm (R : ℝ) (infDist z E)]
  exact and_congr_right fun _ => by
    simpa only [mul_one] using (mul_le_mul_iff_right₀ h (b := (1 : ℝ))
      (c := R * infDist w (observerMarks E z)))

theorem integrable_observerMap {E : Set ℂ} {z : ℂ} (h : 0 < infDist z E)
    {F : ℂ → ℝ} (hi : Integrable F) :
    Integrable (fun w => F (observerMap E z w)) :=
  (hi.comp_add_left z).comp_smul h.ne'

theorem integral_observerMap {E : Set ℂ} {z : ℂ} (h : 0 < infDist z E)
    (F : ℂ → ℝ) (K : Set ℂ) :
    (∫ w in K, F (observerMap E z w)) =
      (infDist z E ^ 2)⁻¹ * ∫ v in observerMap E z '' K, F v := by
  have hp : MeasurePreserving (z + ·) (volume : Measure ℂ) volume :=
    measurePreserving_add_left volume z
  have he : MeasurableEmbedding (z + ·) := (MeasurableEquiv.addLeft z).measurableEmbedding
  rw [observerMap_image, hp.setIntegral_image_emb he]
  simpa only [observerMap, Complex.finrank_real_complex, smul_eq_mul] using
    Measure.setIntegral_comp_smul_of_pos volume (fun u => F (z + u)) K h


private theorem integral_observerMap_le {E K : Set ℂ} {z : ℂ} {R : ℕ}
    {F : ℂ → ℝ} {C b : ℝ} (hd : 0 < infDist z E) (hb : 0 < b)
    (hi : Integrable F) (hF : ∀ w, 0 ≤ F w)
    (hK : observerMap E z '' K ⊆ observerWindow E R z)
    (h : (∫ w in observerWindow E R z, F w) ≤ C * infDist z E ^ 2 * b) :
    (∫ w in K, F (observerMap E z w) / b) ≤ C := by
  rw [integral_div, integral_observerMap hd, div_le_iff₀ hb, inv_mul_le_iff₀ (pow_pos hd 2)]
  have hsub : (∫ v in observerMap E z '' K, F v) ≤ ∫ v in observerWindow E R z, F v :=
    setIntegral_mono_set hi.integrableOn (ae_of_all _ hF) (ae_of_all _ fun _ hv => hK hv)
  exact (hsub.trans h).trans_eq (by ring)

/-- After normalization the local mass bound is independent of the chosen point. -/
theorem Observer.scaled_mass_le {E K : Set ℂ} {z : ℂ} {R : ℕ} {g D : ℂ → ℝ} {δ : ℝ}
    (o : Observer E g D δ z) (hi : Integrable g) (hg : ∀ w, 0 ≤ g w)
    (hK : observerMap E z '' K ⊆ observerWindow E R z) :
    (∫ w in K, g (observerMap E z w) / g z) ≤ observerConstant R :=
  integral_observerMap_le o.away o.positive hi hg hK (o.mass_le R)

/-- The same normalization leaves just the universal constant times the error. -/
theorem Observer.scaled_defect_le {E K : Set ℂ} {z : ℂ} {R : ℕ} {g D : ℂ → ℝ} {δ : ℝ}
    (o : Observer E g D δ z) (hi : Integrable D) (hD : ∀ w, 0 ≤ D w)
    (hK : observerMap E z '' K ⊆ observerWindow E R z) :
    (∫ w in K, D (observerMap E z w) / g z) ≤ observerConstant R * δ :=
  integral_observerMap_le o.away o.positive hi hD hK ((o.defect_le R).trans_eq (by ring))

theorem observerWindow_mono (E : Set ℂ) (z : ℂ) {R L : ℕ} (h : R ≤ L) :
    observerWindow E R z ⊆ observerWindow E L z := by
  intro w hw
  have hh : (R : ℝ) ≤ (L : ℝ) := by exact_mod_cast h
  exact ⟨hw.1.trans (mul_le_mul_of_nonneg_right hh infDist_nonneg),
    hw.2.trans (mul_le_mul_of_nonneg_right hh infDist_nonneg)⟩

/-- Pointwise positive clearance on a compact set suffices to choose one
radius for all sufficiently late observers. A converging sequence of marked
sets only needs to supply the clearance at each point separately. -/
theorem eventually_observerWindow {ι : Type*} {l : Filter ι} {E : ι → Set ℂ} {z : ι → ℂ}
    {K : Set ℂ} (hK : IsCompact K) (hd : ∀ i, 0 < infDist (z i) (E i))
    (hs : ∀ w ∈ K, ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in l, a ≤ infDist w (observerMarks (E i) (z i))) :
    ∃ R : ℕ, ∀ᶠ i in l, observerMap (E i) (z i) '' K ⊆ observerWindow (E i) R (z i) := by
  refine hK.induction_on (p := fun A =>
    ∃ R : ℕ, ∀ᶠ i in l, observerMap (E i) (z i) '' A ⊆ observerWindow (E i) R (z i))
    ?_ ?_ ?_ ?_
  · exact ⟨0, Eventually.of_forall fun _ => by simp⟩
  · rintro A B hAB ⟨R, hR⟩
    exact ⟨R, hR.mono fun _ h => (image_mono hAB).trans h⟩
  · rintro A B ⟨r, hr⟩ ⟨s, hs'⟩
    refine ⟨max r s, ?_⟩
    filter_upwards [hr, hs'] with i hi hj
    rw [image_union]
    exact union_subset (hi.trans (observerWindow_mono _ _ (le_max_left _ _)))
      (hj.trans (observerWindow_mono _ _ (le_max_right _ _)))
  · intro w hw
    obtain ⟨a, ha, he⟩ := hs w hw
    have hp : 0 < a/2 := by positivity
    obtain ⟨R, hR⟩ := exists_nat_gt (max (‖w‖ + a/2) (1 / (a/2)))
    refine ⟨ball w (a/2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w hp), R, ?_⟩
    filter_upwards [he] with i hi
    rintro _ ⟨u, hu, rfl⟩
    rw [observerMap_mem_window_iff (hd i)]
    have hu' : dist u w < a/2 := hu
    constructor
    · have hx := dist_triangle u w 0
      rw [dist_zero_right, dist_zero_right] at hx
      linarith [(le_max_left _ _).trans hR.le]
    · have ht : infDist w (observerMarks (E i) (z i)) ≤
          infDist u (observerMarks (E i) (z i)) + dist u w := by
        rw [dist_comm]
        exact infDist_le_infDist_add_dist
      have hl : a/2 ≤ infDist u (observerMarks (E i) (z i)) := by linarith
      exact ((div_le_iff₀ hp).mp ((le_max_right _ _).trans hR.le)).trans
        (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))


/-- On a compact subset of the complement of a limiting marked set, the
normalized quadratic differentials have bounded local mass and the normalized
defect tends to zero in local `L¹`. Only convergence of the distance functions
at the individual points of the compact set is needed. -/
theorem observer_compact_estimates {ι : Type*} {l : Filter ι} {E : ι → Set ℂ}
    {z : ι → ℂ} {δ : ι → ℝ} {Q : ι → ℂ → ℂ} {D : ι → ℂ → ℝ} {A K : Set ℂ}
    (o : ∀ i, Observer (E i) (fun w => ‖Q i w‖) (D i) (δ i) (z i))
    (hQ : ∀ i, Integrable (fun w => ‖Q i w‖)) (hDi : ∀ i, Integrable (D i))
    (hD : ∀ i w, 0 ≤ D i w) (hδ : Tendsto δ l (𝓝 0))
    (hK : IsCompact K) (ha : IsClosed A) (hne : A.Nonempty) (hd : Disjoint K A)
    (hl : ∀ w ∈ K, Tendsto (fun i => infDist w (observerMarks (E i) (z i))) l (𝓝 (infDist w A))) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
      (∫ w in K, ‖Q i (observerMap (E i) (z i) w) / Q i (z i)‖) ≤ C) ∧
    Tendsto (fun i => ∫ w in K, D i (observerMap (E i) (z i) w) / ‖Q i (z i)‖) l (𝓝 0) := by
  have hs (w : ℂ) (hw : w ∈ K) :
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in l, a ≤ infDist w (observerMarks (E i) (z i)) := by
    have h := (ha.notMem_iff_infDist_pos hne).mp (Set.disjoint_left.mp hd hw)
    exact ⟨infDist w A / 2, half_pos h, (hl w hw).eventually_const_le (half_lt_self h)⟩
  obtain ⟨R, hR⟩ := eventually_observerWindow hK (fun i => (o i).away) hs
  constructor
  · refine ⟨observerConstant R, observerConstant_pos R, ?_⟩
    filter_upwards [hR] with i hi
    simp_rw [norm_div]
    exact (o i).scaled_mass_le (hQ i) (fun _ => norm_nonneg _) hi
  · have ht : Tendsto (fun i => observerConstant R * δ i) l (𝓝 0) := by
      simpa only [mul_zero] using hδ.const_mul (observerConstant R)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · exact Eventually.of_forall fun i =>
        integral_nonneg fun _ => div_nonneg (hD i _) (norm_nonneg _)
    · exact hR.mono fun i hi => (o i).scaled_defect_le (hDi i) (hD i) hi

end MandelbrotArea.Kurik.Rate
