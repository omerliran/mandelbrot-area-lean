module

public import KB.Phases
public import KB.RateBranches
public import MLC.PropositionA3

/-!
# Finding half of the mass away from simple poles

Removing a simple pole leaves a holomorphic function. Its disk mean
controls its size near the center. Integrating the remaining radial
kernel shows that shrinking the radius by 32 retains at most a quarter
of the mass. Inversion gives the same estimate at infinity.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Kurik.Rate

private lemma inv_dist_integral (b : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ z in ball b r, 1 / ‖z - b‖ = 2 * π * r := by
  let φ := (Iio r).indicator fun y : ℝ => 1 / y
  have e : (ball b r).indicator (fun z => 1 / ‖z - b‖) = fun z => φ ‖z - b‖ := by
    funext z
    simp only [φ, indicator, mem_Iio, mem_ball, dist_eq_norm]
  have e' : ∀ y ∈ Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) • φ y =
      (Iio r).indicator (fun _ => (1 : ℝ)) y := by
    intro y hy
    have h : 0 < y := hy
    by_cases h' : y ∈ Iio r
    · simp only [φ, indicator_of_mem h', Complex.finrank_real_complex, smul_eq_mul,
        Nat.add_one_sub_one, pow_one]
      field_simp
    · simp only [φ, indicator_of_notMem h', smul_zero]
  rw [← integral_indicator measurableSet_ball, e, integral_sub_right_eq_self (fun z => φ ‖z‖) b,
    integral_fun_norm_addHaar volume, setIntegral_congr_fun measurableSet_Ioi e',
    setIntegral_indicator measurableSet_Iio, MLC.Quad.ball_volume_real, Complex.finrank_real_complex]
  change (2 : ℕ) • π • (∫ _ in Ioo 0 r, (1 : ℝ)) = _
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hr.le]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Disk means of the regular part give a uniform bound on a quarter disk. -/
private lemma regular_part_bound {g : ℂ → ℝ} {F : ℂ → ℂ} {b : ℂ} {R : ℝ}
    (hR : 0 < R) (hg : IntegrableOn g (ball b R)) (hn : ∀ z, 0 ≤ g z)
    (hF : DifferentiableOn ℂ F (ball b R))
    (he : ∀ z ∈ ball b R, z ≠ b → ‖F z‖ = ‖z - b‖ * g z)
    {w : ℂ} (hw : w ∈ ball b (R / 4)) :
    π * (R / 2) ^ 2 * ‖F w‖ ≤ R * ∫ z in ball b R, g z := by
  have hsub : ball w (3 / 4 * R) ⊆ ball b R := by
    intro z hz
    rw [mem_ball] at hw hz ⊢
    exact (dist_triangle z w b).trans_lt (by linarith)
  have hsub' : ball w (R / 2) ⊆ ball b R :=
    (ball_subset_ball (by linarith : R / 2 ≤ 3 / 4 * R)).trans hsub
  have e := MLC.Ident.area_mean (x := w) (r := R / 2) (by positivity) (by linarith)
    (hF.mono hsub)
  calc
    _ = ‖∫ z in ball w (R / 2), F z‖ := by
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ ∫ z in ball w (R / 2), R * g z := by
      refine norm_integral_le_of_norm_le ((hg.mono_set hsub').const_mul R) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball, Measure.ae_ne _ b] with z hz hzb
      rw [he z (hsub' hz) hzb]
      exact mul_le_mul_of_nonneg_right (mem_ball_iff_norm.mp (hsub' hz)).le (hn z)
    _ ≤ R * ∫ z in ball b R, g z := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hg (ae_of_all _ hn) (Eventually.of_forall hsub')) hR.le

/-- If the density has a holomorphic regular part at the center, its mass
in the inner disk is at most eight times the radius ratio times the mass
in the outer disk. The value at the center is arbitrary. -/
theorem integral_simple_pole_le {g : ℂ → ℝ} {F : ℂ → ℂ} {b : ℂ} {r R : ℝ}
    (hr : 0 < r) (hrr : r ≤ R / 4)
    (hg : IntegrableOn g (ball b R)) (hn : ∀ z, 0 ≤ g z)
    (hF : DifferentiableOn ℂ F (ball b R))
    (he : ∀ z ∈ ball b R, z ≠ b → ‖F z‖ = ‖z - b‖ * g z) :
    (∫ z in ball b r, g z) ≤ 8 * r / R * ∫ z in ball b R, g z := by
  have hR : 0 < R := by linarith
  have hsub : ball b r ⊆ ball b R := ball_subset_ball (by linarith)
  have hi : IntegrableOn (fun z => 1 / ‖z - b‖) (ball b r) :=
    (integrable_indicator_iff measurableSet_ball).mp (MLC.Quad.integrable_inv_norm b r)
  let K := π * (R / 2) ^ 2
  let M := ∫ z in ball b R, g z
  have hk : 0 < K := by unfold K; positivity
  apply (mul_le_mul_iff_right₀ hk).mp
  calc
    _ = ∫ z in ball b r, K * g z := (integral_const_mul _ _).symm
    _ ≤ ∫ z in ball b r, R * M * (1 / ‖z - b‖) := by
      refine integral_mono_ae ((hg.mono_set hsub).const_mul K) (hi.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball, Measure.ae_ne _ b] with z hz hzb
      have h := regular_part_bound hR hg hn hF he (ball_subset_ball hrr hz)
      rw [he z (hsub hz) hzb] at h
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hzb))]
      exact le_trans (le_of_eq (mul_right_comm K (g z) ‖z - b‖)) (by rwa [mul_assoc])
    _ = _ := by
      rw [integral_const_mul, inv_dist_integral b hr]
      unfold K M
      field_simp
      norm_num

variable {ι : Type} [Fintype ι]

/-- Local mass estimate for an actual rational simple-pole differential,
allowing arbitrary assigned values at the marks. -/
theorem integral_at_mark_le {Q : ℂ → ℂ} (hi : Integrable Q)
    {b a : ι → ℂ} (hQ : ∀ z ∉ range b, Q z = kernel b a z)
    (j : ι) {R : ℝ} (hR : 0 < R) (hsep : ∀ i, i ≠ j → b i ∉ ball (b j) R) :
    (∫ z in ball (b j) (R / 32), ‖Q z‖) ≤ (1/4 : ℝ) * ∫ z in ball (b j) R, ‖Q z‖ := by
  let F : ℂ → ℂ := fun z =>
    ∑ i, if i = j then a i else (z - b j) * (a i / (z - b i))
  have hF : DifferentiableOn ℂ F (ball (b j) R) := by
    refine DifferentiableOn.fun_sum fun i _ => ?_
    by_cases hij : i = j
    · simp only [ite_eq_left hij]
      exact differentiableOn_const _
    simp only [ite_eq_right hij]
    refine (differentiableOn_id.sub (differentiableOn_const _)).mul
      ((differentiableOn_const _).div (differentiableOn_id.sub (differentiableOn_const _)) ?_)
    exact fun z hz => sub_ne_zero.mpr (show z ≠ b i from fun e => hsep i hij (e ▸ hz))
  have he (z : ℂ) (hz : z ∈ ball (b j) R) (hne : z ≠ b j) :
      ‖F z‖ = ‖z - b j‖ * ‖Q z‖ := by
    have hz' : z ∉ range b := by
      rintro ⟨i, rfl⟩
      by_cases hij : i = j
      · exact hne (congrArg b hij)
      exact hsep i hij hz
    rw [hQ z hz', ← norm_mul, kernel, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · rw [ite_eq_left hij, hij, mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
    rw [ite_eq_right hij]
  have h := integral_simple_pole_le (r := R / 32) (by positivity) (by linarith)
    hi.norm.integrableOn (fun z => norm_nonneg (Q z)) hF he
  rwa [show 8 * (R / 32) / R = (1 / 4 : ℝ) by field_simp; norm_num] at h

private def invertedDensity (Q : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖Q z⁻¹‖ * ‖deriv (fun w : ℂ => w⁻¹) z‖ ^ 2

private lemma inversion_integral {Q : ℂ → ℂ} (hi : Integrable Q)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (invertedDensity Q) (ball 0 R⁻¹) ∧
    (∫ z in ball 0 R⁻¹, invertedDensity Q z) = ∫ w in (closedBall 0 R)ᶜ, ‖Q w‖ := by
  let B := ball (0 : ℂ) R⁻¹ \ {0}
  have hB : IsOpen B := isOpen_ball.sdiff isClosed_singleton
  have hd : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) B := fun z hz =>
    (hasDerivAt_inv (show z ≠ 0 from hz.2)).differentiableAt.differentiableWithinAt
  have hj : InjOn (fun z : ℂ => z⁻¹) B := fun _ _ _ _ h => inv_injective h
  have he : (fun z : ℂ => z⁻¹) '' B = (closedBall 0 R)ᶜ := by
    ext w
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ≠ 0 := hz.2
      rw [norm_inv, lt_inv_comm₀ hR (norm_pos_iff.mpr hz')]
      exact mem_ball_zero_iff.mp hz.1
    intro hw
    have hp := hR.trans hw
    refine ⟨w⁻¹, ⟨mem_ball_zero_iff.mpr ?_, inv_ne_zero (norm_pos_iff.mp hp)⟩, inv_inv _⟩
    rw [norm_inv]
    exact (inv_lt_inv₀ hp hR).mpr hw
  have h := integral_chart_density hi.norm hB hd hj
  have hae : B =ᵐ[volume] ball (0 : ℂ) R⁻¹ :=
    sdiff_null_ae_eq_self (measure_singleton (0 : ℂ))
  rw [he, integrableOn_congr_set_ae hae, setIntegral_congr_set hae] at h
  exact h

private lemma denominator_ne_zero {R : ℝ} (hR : 0 < R)
    {b z : ℂ} (hb : ‖b‖ ≤ R) (hz : z ∈ ball 0 R⁻¹) : 1 - b * z ≠ 0 := by
  have h : ‖b * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hR).trans_eq (mul_inv_cancel₀ hR.ne'))
  intro e
  rw [← sub_eq_zero.mp e, norm_one] at h
  exact lt_irrefl _ h

private lemma kernel_inversion {b a : ι → ℂ}
    (h₀ : ∑ i, a i = 0) (h₁ : ∑ i, a i * b i = 0)
    {R : ℝ} (hR : 0 < R) (hb : ∀ i, ‖b i‖ ≤ R)
    {z : ℂ} (hz : z ∈ ball 0 R⁻¹) (hne : z ≠ 0) :
    kernel b a z⁻¹ = z ^ 3 * ∑ i, a i * b i ^ 2 / (1 - b i * z) := by
  have he (i : ι) : a i / (z⁻¹ - b i) =
      z * a i + z ^ 2 * (a i * b i) + z ^ 3 * (a i * b i ^ 2 / (1 - b i * z)) := by
    have hd := denominator_ne_zero hR (hb i) hz
    rw [show z⁻¹ - b i = (1 - b i * z) / z by field_simp, div_div_eq_mul_div]
    apply mul_right_cancel₀ hd
    rw [div_mul_cancel₀ _ hd, add_mul, mul_assoc (z ^ 3), div_mul_cancel₀ _ hd]
    ring
  simp_rw [kernel, he, Finset.sum_add_distrib, ← Finset.mul_sum, h₀, h₁, mul_zero, zero_add]

/-- Inverting a differential with the two vanishing moments leaves at
most a simple pole at the origin. The large disk is independent of the
number of marks and of the coefficients. -/
theorem integral_at_infinity_le {Q : ℂ → ℂ} (hi : Integrable Q)
    {b a : ι → ℂ} (hQ : ∀ z ∉ range b, Q z = kernel b a z)
    (h₀ : ∑ i, a i = 0) (h₁ : ∑ i, a i * b i = 0)
    {R : ℝ} (hR : 0 < R) (hb : ∀ i, ‖b i‖ ≤ R) :
    (∫ z in (closedBall 0 (32 * R))ᶜ, ‖Q z‖) ≤ (1/4 : ℝ) * mass Q := by
  let F : ℂ → ℂ := fun z => ∑ i, a i * b i ^ 2 / (1 - b i * z)
  have hF : DifferentiableOn ℂ F (ball 0 R⁻¹) := by
    refine DifferentiableOn.fun_sum fun i _ => ?_
    exact (differentiableOn_const _).div
      ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id))
      (fun _ hz => denominator_ne_zero hR (hb i) hz)
  have he (z : ℂ) (hz : z ∈ ball 0 R⁻¹) (hne : z ≠ 0) :
      ‖F z‖ = ‖z - 0‖ * invertedDensity Q z := by
    have hz' : z⁻¹ ∉ range b := by
      have h : R < ‖z⁻¹‖ := by
        rw [norm_inv, lt_inv_comm₀ hR (norm_pos_iff.mpr hne)]
        exact mem_ball_zero_iff.mp hz
      rintro ⟨i, hi⟩
      rw [← hi] at h
      exact h.not_ge (hb i)
    have hn := norm_ne_zero_iff.mpr hne
    have hk : Q z⁻¹ = z ^ 3 * F z :=
      (hQ z⁻¹ hz').trans (kernel_inversion h₀ h₁ hR hb hz hne)
    rw [invertedDensity, hk, deriv_inv, norm_neg, norm_inv, norm_pow, norm_mul, norm_pow, sub_zero]
    field_simp
  obtain ⟨hi', e⟩ := inversion_integral hi hR
  have e' := (inversion_integral hi (show 0 < 32 * R by positivity)).2
  have hpos : 0 < R⁻¹ := by positivity
  have h := integral_simple_pole_le (r := R⁻¹ / 32) (by positivity) (by linarith)
    hi' (fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) hF he
  have hs : R⁻¹ / 32 = (32 * R)⁻¹ := by rw [mul_inv_rev, div_eq_mul_inv]
  have hk : 8 * (R⁻¹ / 32) / R⁻¹ = (1/4 : ℝ) := by field_simp; norm_num
  rw [hk, hs, e, e'] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi.norm (ae_of_all _ fun _ => norm_nonneg _)) (by norm_num))

/-- Shrinking each of a family of disjoint disks by 32 discards at most
one quarter of the total mass at the finite marks. -/
theorem integral_near_marks_le {Q : ℂ → ℂ} (hi : Integrable Q)
    {b a : ι → ℂ} (hQ : ∀ z ∉ range b, Q z = kernel b a z)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hd : ∀ i j, i ≠ j → Disjoint (ball (b i) (r i)) (ball (b j) (r j))) :
    (∫ z in ⋃ i, ball (b i) (r i / 32), ‖Q z‖) ≤ (1/4 : ℝ) * mass Q := by
  have hs (i : ι) : ball (b i) (r i / 32) ⊆ ball (b i) (r i) :=
    ball_subset_ball (by linarith [hr i])
  have he (i j : ι) (hne : i ≠ j) : b i ∉ ball (b j) (r j) :=
    disjoint_left.mp (hd i j hne) (mem_ball_self (hr i))
  rw [integral_iUnion_fintype (fun _ => measurableSet_ball)
    (fun i j hij => (hd i j hij).mono (hs i) (hs j)) (fun _ => hi.norm.integrableOn)]
  have hu : (∑ i, ∫ z in ball (b i) (r i), ‖Q z‖) ≤ mass Q := by
    rw [← integral_iUnion_fintype (fun _ => measurableSet_ball)
      (fun i j hij => hd i j hij) (fun _ => hi.norm.integrableOn)]
    exact setIntegral_le_integral hi.norm (ae_of_all _ fun _ => norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 1/4))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    integral_at_mark_le hi hQ j (hr j) (fun i hij => he i j hij)

/-- An explicit region with at least half the mass, away from infinity
and every finite pole. -/
theorem half_mass_region {Q : ℂ → ℂ} (hi : Integrable Q)
    {b a : ι → ℂ} (hQ : ∀ z ∉ range b, Q z = kernel b a z)
    (h₀ : ∑ i, a i = 0) (h₁ : ∑ i, a i * b i = 0)
    {R : ℝ} (hR : 0 < R) (hb : ∀ i, ‖b i‖ ≤ R)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hd : ∀ i j, i ≠ j → Disjoint (ball (b i) (r i)) (ball (b j) (r j))) :
    ∃ S : Set ℂ, MeasurableSet S ∧ Disjoint S (range b) ∧
      (1/2 : ℝ) * mass Q ≤ (∫ z in S, ‖Q z‖) ∧
      ∀ z ∈ S, ‖z‖ ≤ 32 * R ∧ ∀ i, r i / 32 ≤ ‖z - b i‖ := by
  let C := closedBall (0 : ℂ) (32 * R)
  let U := ⋃ i, ball (b i) (r i / 32)
  have hC : MeasurableSet C := measurableSet_closedBall
  have hU : MeasurableSet U := MeasurableSet.iUnion fun _ => measurableSet_ball
  refine ⟨C \ U, hC.diff hU, ?_, ?_, ?_⟩
  · refine disjoint_left.mpr ?_
    rintro _ hz ⟨i, rfl⟩
    exact hz.2 (mem_iUnion.mpr ⟨i, mem_ball_self (div_pos (hr i) (by norm_num))⟩)
  · have htail : (∫ z in Cᶜ, ‖Q z‖) ≤ 1/4 * mass Q := integral_at_infinity_le hi hQ h₀ h₁ hR hb
    have hinner : (∫ z in C ∩ U, ‖Q z‖) ≤ 1/4 * mass Q :=
      (setIntegral_mono_set hi.norm.integrableOn (ae_of_all _ fun _ => norm_nonneg _)
        (Eventually.of_forall inter_subset_right)).trans (integral_near_marks_le hi hQ hr hd)
    have hsum : (∫ z in C, ‖Q z‖) + (∫ z in Cᶜ, ‖Q z‖) = mass Q :=
      integral_add_compl hC hi.norm
    have hsplit := integral_inter_add_sdiff hU (hi.norm.integrableOn (s := C))
    linarith only [htail, hinner, hsum, hsplit]
  · intro z hz
    refine ⟨mem_closedBall_zero_iff.mp hz.1, fun i => le_of_not_gt fun h => ?_⟩
    exact hz.2 (mem_iUnion.mpr ⟨i, mem_ball_iff_norm.mpr h⟩)

/-- The observation region of a unit-mass witness in the physical phase
partition. Its outer radius and relative exclusions are uniform in 'n'. -/
theorem Phases.half_mass_region {c : ℂ} (P : Phases c) (n : ℕ) {L : ℂ} {Q : ℂ → ℂ}
    (hw : Witness c (P.p n) L Q) (hi : Integrable Q) (hm : mass Q = 1) :
    ∃ S : Set ℂ, MeasurableSet S ∧ Disjoint S (marks c (P.p n)) ∧
      (1/2 : ℝ) ≤ (∫ z in S, ‖Q z‖) ∧
      ∀ z ∈ S, ‖z‖ ≤ 32 * diam (P.X 0 0) ∧
        ∀ i < P.p n, P.δ / 64 * diam (P.X n i) ≤ ‖z - x c i‖ := by
  obtain ⟨a, h₀, h₁, _, hQ⟩ := hw
  let b : Fin (P.p n) → ℂ := fun i => x c i.val
  let r : Fin (P.p n) → ℝ := fun i => P.δ * diam (P.X n i.val) / 2
  have hr : ∀ i, 0 < r i := fun i => div_pos (mul_pos P.pos (P.size n i.val)) (by norm_num)
  have hb (i : Fin (P.p n)) : ‖b i‖ ≤ diam (P.X 0 0) := by
    have h : b i ∈ P.X 0 0 := by
      rw [← P.congr 0 i.val 0 (by simp [P.start, Nat.mod_one])]
      exact P.mem 0 _
    have hh := dist_le_diam_of_mem (P.compact 0 0).isBounded h (show (0 : ℂ) ∈ P.X 0 0 from P.mem 0 0)
    rwa [dist_zero_right] at hh
  have hd (i j : Fin (P.p n)) (hne : i ≠ j) :
      Disjoint (ball (b i) (r i)) (ball (b j) (r j)) := by
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    have hij : i.val % P.p n ≠ j.val % P.p n := by
      rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
      exact fun e => hne (Fin.ext e)
    refine le_trans ?_ (P.sep n i.val j.val hij (b i) (P.mem _ _) (b j) (P.mem _ _))
    unfold r
    linarith [mul_le_mul_of_nonneg_left (le_max_left (diam (P.X n i.val))
      (diam (P.X n j.val))) P.pos.le,
      mul_le_mul_of_nonneg_left (le_max_right (diam (P.X n i.val))
      (diam (P.X n j.val))) P.pos.le]
  obtain ⟨S, hS, hs, hmass, hgood⟩ := Rate.half_mass_region (b := b) (a := a)
    hi hQ h₀ h₁ (P.size 0 0) hb hr hd
  rw [hm, mul_one] at hmass
  refine ⟨S, hS, hs, hmass, fun z hz => ⟨(hgood z hz).1, fun i hi' => ?_⟩⟩
  refine le_trans ?_ ((hgood z hz).2 ⟨i, hi'⟩)
  exact le_of_eq (by unfold r; ring)

end MandelbrotArea.Kurik.Rate
