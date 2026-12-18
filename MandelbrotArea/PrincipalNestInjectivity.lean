module

public import MandelbrotArea.PrincipalNestLift
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Injectivity of principal-nest returns and antipodal C¹ double-lifting

Discharges both the injectivity hypothesis `hinj` and the antipodal double-lift hypothesis
`hlift2` from `PrincipalNestLift.two_mul_outer_add_image_inner_le_two_mul_succ_of_open_inj`:

1. Antipodal symmetry of Böttcher coordinates & Yoccoz cuts.
2. Connectedness of complements of Yoccoz cuts and puzzle pieces.
3. Elementary continuous logarithm lift, integer winding number, and injectivity on
   non-critical Yoccoz puzzle pieces and concrete principal-nest returns (`hinj`).
4. General antipodal C¹ double-lifting for `quad c` (`hlift2`) and the combined
   principal-nest two-term modulus recurrence.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real BigOperators

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open Renorm Renorm.Julia

/-! ### 1. Antipodal symmetry of Böttcher coordinates, rays, landing points, and Yoccoz cuts -/

public lemma coord_external {c w : ℂ} (h : c ∈ M) (hp : 0 < ‖w‖) (ha : ‖w‖ < 1) :
    Julia.coord c (external c w) = w := by
  rw [Julia.coord, ext_coe h hp ha, Super.bottcher_ray _ (ext h ha)]

public lemma external_value {c w : ℂ} (h : c ∈ M) (hp : 0 < ‖w‖) (ha : ‖w‖ < 1) :
    value c (external c w) = ‖w‖ := by
  rw [← coord_norm, coord_external h hp ha]

public lemma external_neg {c w : ℂ} (h : c ∈ M) (hp : 0 < ‖w‖) (ha : ‖w‖ < 1) :
    external c (-w) = -external c w := by
  set t : ℝ := -Real.log ‖w‖
  have ht : 0 < t := neg_pos.mpr (Real.log_neg hp ha)
  set u : ℂ := ((‖w‖ : ℝ)⁻¹ : ℂ) * w
  have hu : ‖u‖ = 1 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']
  have hwu : (Real.exp (-t) : ℂ) * u = w := by
    have hexp : Real.exp (-t) = ‖w‖ := by
      simp only [t, neg_neg]
      exact Real.exp_log hp
    rw [hexp, ← mul_assoc]
    have hmul : (‖w‖ : ℂ) * ((‖w‖ : ℝ)⁻¹ : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hp.ne'
    rw [hmul, one_mul]
  have hnegwu : (Real.exp (-t) : ℂ) * (-u) = -w := by
    rw [mul_neg, hwu]
  have hq_eq : quad c (external c (-w)) = quad c (external c w) := by
    have h1 := path_iter h (w := -u) (by simpa using hu) ht 1
    have h2 := path_iter h hu ht 1
    have hsq : (-u) ^ (2 ^ 1 : ℕ) = u ^ (2 ^ 1 : ℕ) := by ring
    rw [hsq] at h1
    have hpt : point c (path c (-u) t) 1 = point c (path c u t) 1 := h1.trans h2.symm
    have hpt' : quad c (path c (-u) t) = quad c (path c u t) := by simpa [point] using hpt
    have h1' : path c u t = external c w := by unfold path; rw [hwu]
    have h2' : path c (-u) t = external c (-w) := by unfold path; rw [hnegwu]
    rwa [h1', h2'] at hpt'
  have hsq_eq : (external c (-w)) ^ 2 = (external c w) ^ 2 := by
    simpa [quad] using hq_eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
  · exfalso
    have hcoord : -w = w := by
      have h1 := coord_external h (w := -w) (by simpa using hp) (by simpa using ha)
      have h2 := coord_external h hp ha
      rw [heq] at h1
      exact h1.symm.trans h2
    have hw0 : w = 0 := by
      have : (2 : ℂ) * w = 0 := by linear_combination -hcoord
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    rw [hw0, norm_zero] at hp
    exact lt_irrefl 0 hp
  · exact hneg

public lemma path_neg {c w : ℂ} (h : c ∈ M) (hw : ‖w‖ = 1) {t : ℝ} (ht : 0 < t) :
    path c (-w) t = -path c w t := by
  unfold path
  rw [mul_neg]
  obtain ⟨hp, ha⟩ := radial_bounds hw ht
  exact external_neg h hp ha

public lemma Shrinking.land_neg {c w : ℂ} (h : Shrinking c) (hw : ‖w‖ = 1) :
    land c (-w) = -land c w := by
  have h1 : Tendsto (path c (-w)) (𝓝[>] (0 : ℝ)) (𝓝 (land c (-w))) :=
    Shrinking.approaches h (by simpa using hw)
  have h2 : Tendsto (fun t ↦ -path c w t) (𝓝[>] (0 : ℝ)) (𝓝 (-land c w)) :=
    (Shrinking.approaches h hw).neg
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact path_neg h.mem hw ht

/-- For any squaring-closed `angles` and depth `n ≥ 1`, `yoccozCut c angles R n` is symmetric
under `z ↦ -z`. -/
public theorem neg_mem_yoccozCut {c : ℂ} {angles : Finset ℂ} (h : Shrinking c)
    (hang : ∀ w ∈ angles, ‖w‖ = 1) (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles)
    {R : ℝ} {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ yoccozCut c angles R n) :
    -z ∈ yoccozCut c angles R n := by
  have hzU : z ∈ equipotentialDomain c R := hz.1
  have hznot := hz.2
  simp only [mem_iUnion, Finset.mem_range, mem_preimage, not_exists] at hznot
  refine ⟨(neg_mem_equipotentialDomain_iff c R z).mpr hzU, ?_⟩
  simp only [mem_iUnion, Finset.mem_range, mem_preimage, not_exists]
  intro k hk
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Function.iterate_zero, id_eq]
    intro hbar
    rcases hbar with hray | hext
    · have hq_not : quad c z ∉ yoccozBarrier c angles R := by
        simpa using hznot 1 (by omega)
      have hq_val : Real.exp (-R) < value c (quad c z) := by
        by_contra hle
        exact hq_not (Or.inr (not_lt.mp hle))
      have hz_half : z ∈ equipotentialDomain c (R / 2) := by
        rw [← preimage_quad_equipotentialDomain]
        exact hq_val
      have hneg_half : Real.exp (-(R / 2)) < value c (-z) :=
        (neg_mem_equipotentialDomain_iff c (R / 2) z).mpr hz_half
      simp only [yoccozRayGraph, mem_iUnion] at hray
      obtain ⟨w, hw, t, ⟨ht0, htR⟩, htw⟩ := hray
      have hneg_in_half : -z ∈ yoccozRayGraph c angles (R / 2) := by
        simp only [yoccozRayGraph, mem_iUnion]
        refine ⟨w, hw, t, ⟨ht0, ?_⟩, htw⟩
        by_cases htle : t ≤ 0
        · linarith
        · have htpos : 0 < t := lt_of_not_ge htle
          have hval_t : value c (-z) = Real.exp (-t) := by
            rw [← htw]
            simp only [rayCurve, htle, ↓reduceIte]
            exact path_value h.mem (hang w hw) htpos
          rw [hval_t] at hneg_half
          have : -(R / 2) < -t := Real.exp_lt_exp.mp hneg_half
          linarith
      have hq_in : quad c (-z) ∈ yoccozRayGraph c angles R :=
        mapsTo_quad_yoccozRayGraph h hang hsq hneg_in_half
      have hq_neg : quad c (-z) = quad c z := by unfold quad; ring
      rw [hq_neg] at hq_in
      exact hq_not (Or.inl hq_in)
    · have hval : Real.exp (-R) < value c (-z) :=
        (neg_mem_equipotentialDomain_iff c R z).mpr hzU
      exact not_le_of_gt hval hext
  · have hiter_neg : (quad c)^[k] (-z) = (quad c)^[k] z := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      congr 1
      unfold quad; ring
    rw [hiter_neg]
    exact hznot k hk

/-- For any squaring-closed `angles` and depth `n ≥ 1`, negation preserves the central Yoccoz
puzzle piece `yoccozPiece c angles R n 0`. -/
public theorem neg_mem_yoccozPiece_zero {c : ℂ} {angles : Finset ℂ} (h : Shrinking c)
    (hang : ∀ w ∈ angles, ‖w‖ = 1) (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles)
    {R : ℝ} {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ yoccozPiece c angles R n 0) :
    -z ∈ yoccozPiece c angles R n 0 := by
  have hsub : Neg.neg '' yoccozPiece c angles R n 0 ⊆ yoccozCut c angles R n := by
    rintro _ ⟨y, hy, rfl⟩
    exact neg_mem_yoccozCut h hang hsq hn (puzzlePiece_subset_cut _ _ _ n 0 hy)
  have hconn : IsPreconnected (Neg.neg '' yoccozPiece c angles R n 0) :=
    isPreconnected_connectedComponentIn.image _ continuous_neg.continuousOn
  have h0_cut : (0 : ℂ) ∈ yoccozCut c angles R n := by
    by_contra h0
    rw [yoccozPiece, puzzlePiece, connectedComponentIn_eq_empty (show (0 : ℂ) ∉ puzzleCut (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) n from h0)] at hz
    exact hz
  have h0_mem : (0 : ℂ) ∈ Neg.neg '' yoccozPiece c angles R n 0 :=
    ⟨0, mem_puzzlePiece_self h0_cut, neg_zero⟩
  exact hconn.subset_connectedComponentIn h0_mem hsub ⟨z, hz, rfl⟩

/-! ### 2. Connectedness of complements of Yoccoz cuts and puzzle pieces -/

public lemma isConnected_puncturedClosedBall {r : ℝ} (hr : 0 < r) :
    IsConnected {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ ≤ r} := by
  let f : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hf_cont : Continuous f :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hdom : IsConnected (Ioc (0 : ℝ) r ×ˢ Icc (-π) π) :=
    (isConnected_Ioc hr).prod (isConnected_Icc (by linarith [Real.pi_pos]))
  have himg : f '' (Ioc (0 : ℝ) r ×ˢ Icc (-π) π) = {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ ≤ r} := by
    ext w
    constructor
    · rintro ⟨⟨s, θ⟩, ⟨⟨hs0, hsr⟩, _⟩, rfl⟩
      simp only [f, mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨hs0, hsr⟩
    · rintro ⟨hw0, hwr⟩
      refine ⟨(‖w‖, Complex.arg w), ⟨⟨hw0, hwr⟩, ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩⟩, ?_⟩
      exact Complex.norm_mul_exp_arg_mul_I w
  rw [← himg]
  exact hdom.image f hf_cont.continuousOn

public theorem isConnected_exterior {c : ℂ} (h : c ∈ M) {R : ℝ} (hR : 0 < R) :
    IsConnected {z : ℂ | value c z ≤ Real.exp (-R)} := by
  set r : ℝ := Real.exp (-R)
  have hr_pos : 0 < r := Real.exp_pos (-R)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hR)
  let S : Set ℂ := {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ ≤ r}
  have hcont : ContinuousOn (external c) S := fun w hw ↦
    (external_cont h hw.1 (hw.2.trans_lt hr_lt)).continuousWithinAt
  have himg : external c '' S = {z : ℂ | value c z ≤ r} := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw0, hwr⟩, rfl⟩
      change value c (external c w) ≤ r
      rw [external_value h hw0 (hwr.trans_lt hr_lt)]
      exact hwr
    · intro hz
      have hval_lt : value c z < 1 := lt_of_le_of_lt hz hr_lt
      have hz_not_body : z ∉ body c := fun hb ↦
        hval_lt.ne ((body_iff h).mp hb)
      refine ⟨Julia.coord c z, ?_, invert h hz_not_body⟩
      refine ⟨?_, ?_⟩
      · rw [coord_norm]; exact value_pos c z
      · rw [coord_norm]; exact hz
  rw [← himg]
  exact (isConnected_puncturedClosedBall hr_pos).image (external c) hcont

/-- Every iterated preimage of a ray landing point `land c w` under `(quad c)^[k]` is itself
the landing point of an external ray at a `2^k`-th root of `w`. -/
public lemma exists_preimage_land {c w : ℂ} (h : Shrinking c) (hw : ‖w‖ = 1) :
    ∀ k : ℕ, ∀ z : ℂ, (quad c)^[k] z = land c w →
      ∃ u : ℂ, ‖u‖ = 1 ∧ u ^ (2 ^ k) = w ∧ land c u = z := by
  intro k
  induction k with
  | zero =>
    intro z hz
    exact ⟨w, hw, by simp, hz.symm⟩
  | succ k ih =>
    intro z hz
    have hz' : (quad c)^[k] (quad c z) = land c w := by
      rwa [Function.iterate_succ_apply] at hz
    obtain ⟨v, hv_norm, hv_pow, hv_land⟩ := ih (quad c z) hz'
    let u₁ : ℂ := Complex.exp (((Complex.arg v / 2 : ℝ) : ℂ) * Complex.I)
    have hu₁_norm : ‖u₁‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hu₁_sq : u₁ ^ 2 = v := by
      have harg : u₁ ^ 2 = Complex.exp ((Complex.arg v : ℂ) * Complex.I) := by
        rw [sq, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [harg]
      have hpolar := Complex.norm_mul_exp_arg_mul_I v
      rw [hv_norm, Complex.ofReal_one, one_mul] at hpolar
      exact hpolar
    have hq_u₁ : quad c (land c u₁) = quad c z := by
      have h1 := Shrinking.land_iter h hu₁_norm 1
      have h1' : quad c (land c u₁) = land c (u₁ ^ 2) := by
        simpa [point] using h1
      rw [h1', hu₁_sq, hv_land]
    have hsq_eq : (land c u₁) ^ 2 = z ^ 2 := by
      simpa [quad] using hq_u₁
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
    · refine ⟨u₁, hu₁_norm, ?_, heq⟩
      rw [pow_succ', pow_mul, hu₁_sq, hv_pow]
    · refine ⟨-u₁, by simpa using hu₁_norm, ?_, ?_⟩
      · rw [pow_succ', pow_mul]
        have : (-u₁) ^ 2 = v := by rw [neg_sq, hu₁_sq]
        rw [this, hv_pow]
      · rw [Shrinking.land_neg h hu₁_norm, hneg, neg_neg]

/-- The complement `(yoccozCut c angles R n)ᶜ` is connected. -/
public theorem isConnected_compl_yoccozCut {c : ℂ} {angles : Finset ℂ} (h : Shrinking c)
    (hang : ∀ w ∈ angles, ‖w‖ = 1) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    IsConnected (yoccozCut c angles R n)ᶜ := by
  set E : Set ℂ := {z : ℂ | value c z ≤ Real.exp (-(R / 2 ^ n))}
  have hRn_pos : 0 < R / 2 ^ n := div_pos hR (by positivity)
  have hE_conn : IsConnected E := isConnected_exterior h.mem hRn_pos
  have hE_sub : E ⊆ (yoccozCut c angles R n)ᶜ := by
    intro z hz hcut
    have hnot := hcut.2
    simp only [mem_iUnion, Finset.mem_range, mem_preimage, not_exists] at hnot
    have hnotin := hnot n (Nat.lt_succ_self n)
    have hval : value c ((quad c)^[n] z) ≤ Real.exp (-R) := by
      have h1 : value c ((quad c)^[n] z) = (value c z) ^ (2 ^ n) := by
        simpa [point] using value_iter c z n
      rw [h1]
      have hpow : (Real.exp (-(R / 2 ^ n))) ^ (2 ^ n) = Real.exp (-R) := by
        rw [← Real.exp_nat_mul]
        congr 1
        have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
        push_cast
        field_simp
      rw [← hpow]
      exact pow_le_pow_left₀ (value_pos c z).le hz (2 ^ n)
    exact hnotin (Or.inr hval)
  have hreach : ∀ z ∈ (yoccozCut c angles R n)ᶜ,
      ∃ S : Set ℂ, IsConnected S ∧ z ∈ S ∧ S ⊆ (yoccozCut c angles R n)ᶜ ∧ (S ∩ E).Nonempty := by
    intro z hz
    by_cases hzE : z ∈ E
    · exact ⟨E, hE_conn, hzE, hE_sub, ⟨z, hzE, hzE⟩⟩
    · have hval_gt : Real.exp (-(R / 2 ^ n)) < value c z := not_le.mp hzE
      have hzU : z ∈ equipotentialDomain c R := by
        refine equipotentialDomain_mono c ?_ hval_gt
        have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        exact div_le_self hR.le h1
      have hhit : ∃ k ∈ Finset.range (n + 1), (quad c)^[k] z ∈ yoccozBarrier c angles R := by
        by_contra hnone
        push Not at hnone
        apply hz
        refine ⟨hzU, ?_⟩
        simp only [mem_iUnion, Finset.mem_range, mem_preimage, not_exists]
        exact fun k hk ↦ hnone k (Finset.mem_range.mpr hk)
      obtain ⟨k, hk_range, hk_bar⟩ := hhit
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range)
      have hk_val_gt : Real.exp (-R) < value c ((quad c)^[k] z) := by
        have hpow_le : (2 : ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hk_le
        have hdiv_le : R / 2 ^ n ≤ R / 2 ^ k :=
          div_le_div_of_nonneg_left hR.le (by positivity) hpow_le
        have hz_k : z ∈ equipotentialDomain c (R / 2 ^ k) :=
          lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hval_gt
        rw [← preimage_quad_iter_equipotentialDomain] at hz_k
        exact hz_k
      have hk_ray : (quad c)^[k] z ∈ yoccozRayGraph c angles R :=
        hk_bar.resolve_right (not_le_of_gt hk_val_gt)
      simp only [yoccozRayGraph, mem_iUnion] at hk_ray
      obtain ⟨w, hw, s, ⟨hs0, hsR⟩, hsw⟩ := hk_ray
      have hw_norm : ‖w‖ = 1 := hang w hw
      have hex_u : ∃ u : ℂ, ‖u‖ = 1 ∧ u ^ (2 ^ k) = w ∧ z ∈ closedRay c u (R / 2 ^ k) := by
        by_cases hzb : z ∈ body c
        · have hfk_body : (quad c)^[k] z ∈ body c := by
            have h1 := (body_iff h.mem).mp hzb
            apply (body_iff h.mem).mpr
            have h2 : value c ((quad c)^[k] z) = (value c z) ^ (2 ^ k) := by
              simpa [point] using value_iter c z k
            rw [h2, h1, one_pow]
          have hs_eq : rayCurve c w s = land c w := by
            by_cases hsle : s ≤ 0
            · simp [rayCurve, hsle]
            · exfalso
              have hspos : 0 < s := lt_of_not_ge hsle
              have hval1 : value c ((quad c)^[k] z) = 1 := (body_iff h.mem).mp hfk_body
              rw [← hsw] at hval1
              simp only [rayCurve, hsle, ↓reduceIte] at hval1
              rw [path_value h.mem hw_norm hspos] at hval1
              exact (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hspos)).ne hval1
          have hfk_land : (quad c)^[k] z = land c w := by rw [← hsw, hs_eq]
          obtain ⟨u, hu_norm, hu_pow, hu_land⟩ := exists_preimage_land h hw_norm k z hfk_land
          refine ⟨u, hu_norm, hu_pow, ?_⟩
          rw [← hu_land]
          exact land_mem_closedRay (by positivity)
        · have hv_pos : 0 < value c z := value_pos c z
          have hv_lt : value c z < 1 :=
            lt_of_le_of_ne (value_le c z) (mt (body_iff h.mem).mpr hzb)
          set t : ℝ := -Real.log (value c z)
          have ht_pos : 0 < t := neg_pos.mpr (Real.log_neg hv_pos hv_lt)
          set u : ℂ := ((value c z : ℝ)⁻¹ : ℂ) * Julia.coord c z
          have hu_norm : ‖u‖ = 1 := by
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
              coord_norm, inv_mul_cancel₀ hv_pos.ne']
          have hz_path : path c u t = z := by
            unfold path
            have hexp : Real.exp (-t) = value c z := by
              simp only [t, neg_neg]; exact Real.exp_log hv_pos
            rw [hexp, ← mul_assoc]
            have hmul : (value c z : ℂ) * ((value c z : ℝ)⁻¹ : ℂ) = 1 := by
              exact_mod_cast mul_inv_cancel₀ hv_pos.ne'
            rw [hmul, one_mul]
            exact invert h.mem hzb
          have hfk_path : (quad c)^[k] z = path c (u ^ (2 ^ k)) (2 ^ k * t) := by
            rw [← hz_path]
            simpa [point] using path_iter h.mem hu_norm ht_pos k
          have hs_pos : 0 < s := by
            by_contra hsle
            push Not at hsle
            have hfk_land : (quad c)^[k] z = land c w := by
              rw [← hsw]; simp [rayCurve, hsle]
            have hval1 : value c ((quad c)^[k] z) = 1 :=
              (body_iff h.mem).mp (hfk_land ▸ Shrinking.land_mem h hw_norm)
            rw [hfk_path, path_value h.mem (elevated hu_norm k) (by positivity)] at hval1
            exact (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity : 0 < (2 : ℝ) ^ k * t))).ne hval1
          have hpath_eq : path c (u ^ (2 ^ k)) (2 ^ k * t) = path c w s := by
            rw [← hfk_path, ← hsw]
            simp [rayCurve, not_le.mpr hs_pos]
          obtain ⟨hp1, ha1⟩ := radial_bounds (elevated hu_norm k) (by positivity : 0 < (2 : ℝ) ^ k * t)
          obtain ⟨hp2, ha2⟩ := radial_bounds hw_norm hs_pos
          have hcoord_eq :
              (Real.exp (-((2 : ℝ) ^ k * t)) : ℂ) * u ^ (2 ^ k) =
                (Real.exp (-s) : ℂ) * w := by
            have hc1 := coord_external h.mem hp1 ha1
            have hc2 := coord_external h.mem hp2 ha2
            change external c ((Real.exp (-((2 : ℝ) ^ k * t)) : ℂ) * u ^ (2 ^ k)) =
              external c ((Real.exp (-s) : ℂ) * w) at hpath_eq
            rw [hpath_eq] at hc1
            exact hc1.symm.trans hc2
          have hexp_eq : Real.exp (-((2 : ℝ) ^ k * t)) = Real.exp (-s) := by
            have hnorm := congrArg norm hcoord_eq
            rwa [radial_norm (elevated hu_norm k), radial_norm hw_norm] at hnorm
          have ht_eq : (2 : ℝ) ^ k * t = s := by
            have := Real.exp_injective hexp_eq
            linarith
          have hu_pow : u ^ (2 ^ k) = w := by
            rw [hexp_eq] at hcoord_eq
            have hne : (Real.exp (-s) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (-s)).ne'
            exact mul_left_cancel₀ hne hcoord_eq
          refine ⟨u, hu_norm, hu_pow, ?_⟩
          rw [← hz_path]
          refine path_mem_closedRay ht_pos ?_
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)]
          linarith
      obtain ⟨u, hu_norm, hu_pow, hz_ray⟩ := hex_u
      let S : Set ℂ := closedRay c u (R / 2 ^ k)
      have hS_conn : IsConnected S := by
        have hdom : IsConnected (Icc (0 : ℝ) (R / 2 ^ k)) := isConnected_Icc (by positivity)
        exact hdom.image (rayCurve c u) (continuousOn_rayCurve h hu_norm (R / 2 ^ k))
      have hS_sub : S ⊆ (yoccozCut c angles R n)ᶜ := by
        rintro _ ⟨τ, ⟨hτ0, hτR⟩, rfl⟩ hcut
        have hnot := hcut.2
        simp only [mem_iUnion, Finset.mem_range, mem_preimage, not_exists] at hnot
        refine hnot k (Finset.mem_range.mp hk_range) (Or.inl ?_)
        simp only [yoccozRayGraph, mem_iUnion]
        refine ⟨w, hw, ?_⟩
        by_cases hτle : τ ≤ 0
        · simp only [rayCurve, hτle, ↓reduceIte]
          have hiter := Shrinking.land_iter h hu_norm k
          have hq : (quad c)^[k] (land c u) = land c (u ^ (2 ^ k)) := by
            simpa [point] using hiter
          rw [hq, hu_pow]
          exact land_mem_closedRay hR.le
        · have hτpos : 0 < τ := lt_of_not_ge hτle
          simp only [rayCurve, hτle, ↓reduceIte]
          have hiter := path_iter h.mem hu_norm hτpos k
          have hq : (quad c)^[k] (path c u τ) = path c (u ^ (2 ^ k)) (2 ^ k * τ) := by
            simpa [point] using hiter
          rw [hq, hu_pow]
          refine path_mem_closedRay (by positivity) ?_
          have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mp hτR
          linarith
      have hS_meet : (S ∩ E).Nonempty := by
        refine ⟨path c u (R / 2 ^ k), path_mem_closedRay (by positivity) le_rfl, ?_⟩
        change value c (path c u (R / 2 ^ k)) ≤ Real.exp (-(R / 2 ^ n))
        rw [path_value h.mem hu_norm (by positivity)]
        apply Real.exp_le_exp.mpr
        have hpow_le : (2 : ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hk_le
        have hdiv_le : R / 2 ^ n ≤ R / 2 ^ k :=
          div_le_div_of_nonneg_left hR.le (by positivity) hpow_le
        linarith
      exact ⟨S, hS_conn, hz_ray, hS_sub, hS_meet⟩
  refine ⟨hE_conn.nonempty.mono hE_sub, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro A B hA hB hAB hdisj
  have hdisjE : E ∩ (A ∩ B) = ∅ := Set.subset_eq_empty (Set.inter_subset_inter_left _ hE_sub) hdisj
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hE_conn.isPreconnected A B hA hB
      (hE_sub.trans hAB) hdisjE with hEA | hEB
  · left
    intro z hz
    obtain ⟨S, hS_conn, hzS, hS_sub, ⟨e, heS, heE⟩⟩ := hreach z hz
    have hdisjS : S ∩ (A ∩ B) = ∅ := Set.subset_eq_empty (Set.inter_subset_inter_left _ hS_sub) hdisj
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hS_conn.isPreconnected A B hA hB
        (hS_sub.trans hAB) hdisjS with hSA | hSB
    · exact hSA hzS
    · exfalso
      have : e ∈ (yoccozCut c angles R n)ᶜ ∩ (A ∩ B) := ⟨hS_sub heS, hEA heE, hSB heS⟩
      rw [hdisj] at this; exact this
  · right
    intro z hz
    obtain ⟨S, hS_conn, hzS, hS_sub, ⟨e, heS, heE⟩⟩ := hreach z hz
    have hdisjS : S ∩ (A ∩ B) = ∅ := Set.subset_eq_empty (Set.inter_subset_inter_left _ hS_sub) hdisj
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hS_conn.isPreconnected A B hA hB
        (hS_sub.trans hAB) hdisjS with hSA | hSB
    · exfalso
      have : e ∈ (yoccozCut c angles R n)ᶜ ∩ (A ∩ B) := ⟨hS_sub heS, hSA heS, hEB heE⟩
      rw [hdisj] at this; exact this
    · exact hSB hzS

/-- If `U ⊆ ℂ` is open and `Uᶜ` is connected, then for every `x ∈ U` the complement of the
connected component `connectedComponentIn U x` is also connected. -/
public theorem isConnected_compl_connectedComponentIn {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsConnected Uᶜ) (x : ℂ) :
    IsConnected (connectedComponentIn U x)ᶜ := by
  set P := connectedComponentIn U x
  have hP_sub : P ⊆ U := connectedComponentIn_subset U x
  have hP_open : IsOpen P := hU.connectedComponentIn
  have hUc_sub : Uᶜ ⊆ Pᶜ := compl_subset_compl.mpr hP_sub
  have hUP_open : IsOpen (U \ P) := by
    rw [isOpen_iff_forall_mem_open]
    intro y ⟨hyU, hyP⟩
    refine ⟨connectedComponentIn U y, ?_, hU.connectedComponentIn, mem_connectedComponentIn hyU⟩
    intro z hz
    refine ⟨connectedComponentIn_subset U y hz, fun hzP ↦ hyP ?_⟩
    have heq : connectedComponentIn U y = P :=
      (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hzP).symm
    rw [← heq]
    exact mem_connectedComponentIn hyU
  refine ⟨hUc.nonempty.mono hUc_sub, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro A B hA hB hAB hdisj
  have hdisjU : Uᶜ ∩ (A ∩ B) = ∅ := Set.subset_eq_empty (Set.inter_subset_inter_left _ hUc_sub) hdisj
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hUc.isPreconnected A B hA hB
      (hUc_sub.trans hAB) hdisjU with hUA | hUB
  · left
    set S : Set ℂ := Pᶜ ∩ B
    have hS_closed : IsClosed S := hP_open.isClosed_compl.inter hB
    have hS_eq : S = (U \ P) ∩ Aᶜ := by
      ext z
      constructor
      · rintro ⟨hzP, hzB⟩
        refine ⟨⟨?_, hzP⟩, fun hzA ↦ by
          have : z ∈ Pᶜ ∩ (A ∩ B) := ⟨hzP, hzA, hzB⟩
          rw [hdisj] at this; exact this⟩
        by_contra hzU
        have : z ∈ Pᶜ ∩ (A ∩ B) := ⟨hzP, hUA hzU, hzB⟩
        rw [hdisj] at this; exact this
      · rintro ⟨⟨_, hzP⟩, hzA⟩
        exact ⟨hzP, (hAB hzP).resolve_left hzA⟩
    have hS_open : IsOpen S := by rw [hS_eq]; exact hUP_open.inter hA.isOpen_compl
    have hS_clopen : IsClopen S := ⟨hS_closed, hS_open⟩
    rcases isClopen_iff.mp hS_clopen with hS_empty | hS_univ
    · intro z hzP
      rcases hAB hzP with hzA | hzB
      · exact hzA
      · exact False.elim (by
          have : z ∈ S := ⟨hzP, hzB⟩
          rw [hS_empty] at this
          exact this)
    · exfalso
      obtain ⟨e, heU⟩ := hUc.nonempty
      have heS : e ∈ S := by rw [hS_univ]; trivial
      have : e ∈ Pᶜ ∩ (A ∩ B) := ⟨hUc_sub heU, hUA heU, heS.2⟩
      rw [hdisj] at this; exact this
  · right
    set S : Set ℂ := Pᶜ ∩ A
    have hS_closed : IsClosed S := hP_open.isClosed_compl.inter hA
    have hS_eq : S = (U \ P) ∩ Bᶜ := by
      ext z
      constructor
      · rintro ⟨hzP, hzA⟩
        refine ⟨⟨?_, hzP⟩, fun hzB ↦ by
          have : z ∈ Pᶜ ∩ (A ∩ B) := ⟨hzP, hzA, hzB⟩
          rw [hdisj] at this; exact this⟩
        by_contra hzU
        have : z ∈ Pᶜ ∩ (A ∩ B) := ⟨hzP, hzA, hUB hzU⟩
        rw [hdisj] at this; exact this
      · rintro ⟨⟨_, hzP⟩, hzB⟩
        exact ⟨hzP, (hAB hzP).resolve_right hzB⟩
    have hS_open : IsOpen S := by rw [hS_eq]; exact hUP_open.inter hB.isOpen_compl
    have hS_clopen : IsClopen S := ⟨hS_closed, hS_open⟩
    rcases isClopen_iff.mp hS_clopen with hS_empty | hS_univ
    · intro z hzP
      rcases hAB hzP with hzA | hzB
      · exact False.elim (by
          have : z ∈ S := ⟨hzP, hzA⟩
          rw [hS_empty] at this
          exact this)
      · exact hzB
    · exfalso
      obtain ⟨e, heU⟩ := hUc.nonempty
      have heS : e ∈ S := by rw [hS_univ]; trivial
      have : e ∈ Pᶜ ∩ (A ∩ B) := ⟨hUc_sub heU, heS.2, hUB heU⟩
      rw [hdisj] at this; exact this

/-- The complement of every Yoccoz puzzle piece is connected. -/
public theorem isConnected_compl_yoccozPiece {c : ℂ} {angles : Finset ℂ} (h : Shrinking c)
    (hang : ∀ w ∈ angles, ‖w‖ = 1) {R : ℝ} (hR : 0 < R) (n : ℕ) (x : ℂ) :
    IsConnected (yoccozPiece c angles R n x)ᶜ :=
  isConnected_compl_connectedComponentIn
    (isOpen_puzzleCut n (continuous_quad c) (isOpen_equipotentialDomain c R)
      (isClosed_yoccozBarrier h hang R))
    (isConnected_compl_yoccozCut h hang hR n) x

/-! ### 3. Elementary continuous logarithm lift and integer winding number -/

private lemma continuousOn_int_valued_const {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hint : ∀ t ∈ Icc a b, ∃ m : ℤ, f t = m) :
    ∀ t ∈ Icc a b, f t = f a := by
  intro t ht
  by_contra hne
  obtain ⟨m, hm⟩ := hint a ⟨le_rfl, hab⟩
  obtain ⟨n, hn⟩ := hint t ht
  have hmn : m ≠ n := fun h ↦ hne (by rw [hm, hn, h])
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hmid : (m : ℝ) + (1 / 2 : ℝ) ∈ Icc (f a) (f t) := by
      rw [hm, hn]
      have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      constructor <;> linarith
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht.1 (hf.mono hsub) hmid
    obtain ⟨k, hk⟩ := hint s (hsub hs)
    rw [hk] at hfs
    have h1 : (m : ℝ) < (k : ℝ) := by linarith
    have h2 : (k : ℝ) < (m : ℝ) + 1 := by linarith
    have h1' : m < k := by exact_mod_cast h1
    have h2' : k < m + 1 := by exact_mod_cast h2
    omega
  · have hmid : (n : ℝ) + (1 / 2 : ℝ) ∈ Icc (f t) (f a) := by
      rw [hm, hn]
      have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      constructor <;> linarith
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' ht.1 (hf.mono hsub) hmid
    obtain ⟨k, hk⟩ := hint s (hsub hs)
    rw [hk] at hfs
    have h1 : (n : ℝ) < (k : ℝ) := by linarith
    have h2 : (k : ℝ) < (n : ℝ) + 1 := by linarith
    have h1' : n < k := by exact_mod_cast h1
    have h2' : k < n + 1 := by exact_mod_cast h2
    omega

public lemma exp_lift_sub_const {a b : ℝ} (hab : a ≤ b) {L₁ L₂ : ℝ → ℂ}
    (hL₁ : ContinuousOn L₁ (Icc a b)) (hL₂ : ContinuousOn L₂ (Icc a b))
    (hexp : ∀ t ∈ Icc a b, Complex.exp (L₁ t) = Complex.exp (L₂ t)) :
    ∀ t ∈ Icc a b, L₁ t - L₂ t = L₁ a - L₂ a := by
  have him : ∀ t ∈ Icc a b, ((L₁ t - L₂ t).im / (2 * π)) = ((L₁ a - L₂ a).im / (2 * π)) := by
    refine continuousOn_int_valued_const hab ?_ ?_
    · exact (Complex.continuous_im.comp_continuousOn (hL₁.sub hL₂)).div_const (2 * π)
    · intro t ht
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp t ht)
      refine ⟨m, ?_⟩
      have hsub : L₁ t - L₂ t = m * (2 * π * Complex.I) := by linear_combination hm
      rw [hsub]
      simp [Complex.mul_im, Real.pi_ne_zero]
  intro t ht
  obtain ⟨mt, hmt⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp t ht)
  obtain ⟨ma, hma⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp a ⟨le_rfl, hab⟩)
  have hst : L₁ t - L₂ t = mt * (2 * π * Complex.I) := by linear_combination hmt
  have hsa : L₁ a - L₂ a = ma * (2 * π * Complex.I) := by linear_combination hma
  have heq_im := him t ht
  rw [hst, hsa] at heq_im
  simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    Complex.re_ofNat, Complex.im_ofNat] at heq_im
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  have hm_eq : (mt : ℝ) = (ma : ℝ) := by
    field_simp [h2pi] at heq_im
    linarith
  have hm_int : mt = ma := by exact_mod_cast hm_eq
  rw [hst, hsa, hm_int]

private lemma mem_slitPlane_of_norm_sub_one_lt_one {z : ℂ} (hz : ‖z - 1‖ < 1) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm (z - 1)
  have h1 : (z - 1).re = z.re - 1 := by simp
  rw [h1] at hre
  linarith [(abs_lt.mp (hre.trans_lt hz)).1]

public theorem exists_continuousOn_exp_lift {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Icc (0 : ℝ) 1)) (hγ0 : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc (0 : ℝ) 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = γ t := by
  have hnorm_cont : ContinuousOn (fun t ↦ ‖γ t‖) (Icc (0 : ℝ) 1) := hγ.norm
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hnorm_cont
  set δ : ℝ := ‖γ t₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hγ0 t₀ ht₀)
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hγ
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨η, hη, hdist⟩ := hunif δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN
    exact not_lt_of_ge (div_nonneg zero_le_one hη.le) hN
  have hstep : (1 : ℝ) / N < η := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N)]
    have := (div_lt_iff₀ hη).mp hN
    linarith
  have hind : ∀ k ≤ N, ∃ L : ℝ → ℂ,
      ContinuousOn L (Icc (0 : ℝ) ((k : ℝ) / N)) ∧
      ∀ t ∈ Icc (0 : ℝ) ((k : ℝ) / N), Complex.exp (L t) = γ t := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ Complex.log (γ 0), continuousOn_const, fun t ht ↦ ?_⟩
      simp only [Nat.cast_zero, zero_div, Icc_self, mem_singleton_iff] at ht
      subst ht
      exact Complex.exp_log (hγ0 0 ⟨le_rfl, zero_le_one⟩)
    | succ k ih =>
      intro hkN
      obtain ⟨Lk, hLk_cont, hLk_exp⟩ := ih (by omega)
      set a : ℝ := (k : ℝ) / N
      set b : ℝ := ((k + 1 : ℕ) : ℝ) / N
      have ha0 : 0 ≤ a := by positivity
      have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
      have hb1 : b ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < N)).mpr (by exact_mod_cast hkN)
      have hba : b - a = 1 / (N : ℝ) := by
        simp only [a, b, Nat.cast_add, Nat.cast_one]
        ring
      let Rk : ℝ → ℂ := fun t ↦ Lk a + Complex.log (γ t / γ a)
      have hratio_slit : ∀ t ∈ Icc a b, γ t / γ a ∈ Complex.slitPlane := by
        intro t ht
        apply mem_slitPlane_of_norm_sub_one_lt_one
        have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, hab.trans hb1⟩
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans ht.1, ht.2.trans hb1⟩
        have hga_ne : γ a ≠ 0 := hγ0 a ha_mem
        have hsub : γ t / γ a - 1 = (γ t - γ a) / γ a := by field_simp [hga_ne]
        rw [hsub, norm_div]
        have hdt : dist t a < η := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          exact lt_of_le_of_lt (by linarith [ht.2, hba]) hstep
        have hnum : ‖γ t - γ a‖ < δ := by
          simpa [Complex.dist_eq] using hdist t ht_mem a ha_mem hdt
        have hden : δ ≤ ‖γ a‖ := hmin ha_mem
        exact (div_lt_one (lt_of_lt_of_le hδ hden)).mpr (lt_of_lt_of_le hnum hden)
      have hRk_cont : ContinuousOn Rk (Icc a b) := by
        refine continuousOn_const.add ?_
        intro t ht
        have hdiv_cont : ContinuousWithinAt (fun s ↦ γ s / γ a) (Icc a b) t :=
          (hγ.mono (Icc_subset_Icc ha0 hb1) t ht).div_const (γ a)
        exact ContinuousAt.comp_continuousWithinAt (g := Complex.log) (continuousAt_clog (hratio_slit t ht)) hdiv_cont
      have hRk_a : Rk a = Lk a := by
        have hga_ne : γ a ≠ 0 := hγ0 a ⟨ha0, hab.trans hb1⟩
        simp [Rk, div_self hga_ne]
      have hRk_exp : ∀ t ∈ Icc a b, Complex.exp (Rk t) = γ t := by
        intro t ht
        have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, hab.trans hb1⟩
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans ht.1, ht.2.trans hb1⟩
        have hga_ne : γ a ≠ 0 := hγ0 a ha_mem
        have hgt_ne : γ t ≠ 0 := hγ0 t ht_mem
        rw [show Rk t = Lk a + Complex.log (γ t / γ a) from rfl, Complex.exp_add,
          hLk_exp a ⟨ha0, le_rfl⟩, Complex.exp_log (div_ne_zero hgt_ne hga_ne),
          mul_div_cancel₀ _ hga_ne]
      let L : ℝ → ℂ := fun t ↦ if t ≤ a then Lk t else Rk t
      have hL_left : ContinuousOn L (Icc (0 : ℝ) a) :=
        hLk_cont.congr fun t ht ↦ by simp [L, ht.2]
      have hL_right : ContinuousOn L (Icc a b) :=
        hRk_cont.congr fun t ht ↦ by
          by_cases hta : t ≤ a
          · have hteq : t = a := le_antisymm hta ht.1
            subst hteq
            simp [L, hRk_a]
          · simp [L, hta]
      have hunion : Icc (0 : ℝ) b = Icc (0 : ℝ) a ∪ Icc a b := (Icc_union_Icc_eq_Icc ha0 hab).symm
      refine ⟨L, ?_, ?_⟩
      · rw [hunion]
        exact hL_left.union_of_isClosed hL_right isClosed_Icc isClosed_Icc
      · intro t ht
        by_cases hta : t ≤ a
        · simp only [L, hta, ↓reduceIte]
          exact hLk_exp t ⟨ht.1, hta⟩
        · simp only [L, hta, ↓reduceIte]
          exact hRk_exp t ⟨(not_le.mp hta).le, ht.2⟩
  obtain ⟨L, hL_cont, hL_exp⟩ := hind N le_rfl
  have hNN : ((N : ℝ) / N) = 1 := div_self (by positivity)
  rw [hNN] at hL_cont hL_exp
  exact ⟨L, hL_cont, hL_exp⟩

open Classical in
public def loopWind (γ : ℝ → ℂ) (w : ℂ) : ℤ :=
  if h : ContinuousOn γ (Icc (0 : ℝ) 1) ∧ γ 0 = γ 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ w then
    let L := Classical.choose (exists_continuousOn_exp_lift (h.1.sub continuousOn_const)
      (fun t ht ↦ sub_ne_zero.mpr (h.2.2 t ht)))
    Classical.choose (Complex.exp_eq_exp_iff_exists_int.mp (by
      have hL := (Classical.choose_spec (exists_continuousOn_exp_lift (h.1.sub continuousOn_const)
        (fun t ht ↦ sub_ne_zero.mpr (h.2.2 t ht)))).2
      have h1 := hL 1 ⟨zero_le_one, le_rfl⟩
      have h0 := hL 0 ⟨le_rfl, zero_le_one⟩
      change Complex.exp (L 1) = Complex.exp (L 0)
      rw [h1, h0]
      simp [h.2.1]))
  else 0

public theorem loopWind_spec {γ : ℝ → ℂ} {w : ℂ}
    (hγ : ContinuousOn γ (Icc (0 : ℝ) 1)) (hclosed : γ 0 = γ 1)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ w)
    {L : ℝ → ℂ} (hL : ContinuousOn L (Icc (0 : ℝ) 1))
    (hL_exp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = γ t - w) :
    L 1 - L 0 = (loopWind γ w : ℂ) * (2 * π * Complex.I) := by
  have hcond : ContinuousOn γ (Icc (0 : ℝ) 1) ∧ γ 0 = γ 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ w :=
    ⟨hγ, hclosed, hne⟩
  rw [loopWind, dite_eq_left hcond]
  set hex := exists_continuousOn_exp_lift (hγ.sub continuousOn_const)
    (fun t ht ↦ sub_ne_zero.mpr (hne t ht))
  set L₀ := Classical.choose hex
  have hL₀_cont : ContinuousOn L₀ (Icc (0 : ℝ) 1) := (Classical.choose_spec hex).1
  have hL₀_exp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L₀ t) = γ t - w := (Classical.choose_spec hex).2
  have hdiff := exp_lift_sub_const zero_le_one hL hL₀_cont
    (fun t ht ↦ (hL_exp t ht).trans (hL₀_exp t ht).symm) 1 ⟨zero_le_one, le_rfl⟩
  have hL_eq : L 1 - L 0 = L₀ 1 - L₀ 0 := by linear_combination hdiff
  rw [hL_eq]
  have hexp10 : Complex.exp (L₀ 1) = Complex.exp (L₀ 0) := by
    rw [hL₀_exp 1 ⟨zero_le_one, le_rfl⟩, hL₀_exp 0 ⟨le_rfl, zero_le_one⟩, hclosed]
  have hm := Classical.choose_spec (Complex.exp_eq_exp_iff_exists_int.mp hexp10)
  linear_combination hm

public lemma loopWind_eq_of_lift {γ : ℝ → ℂ} {w : ℂ}
    (hγ : ContinuousOn γ (Icc (0 : ℝ) 1)) (hclosed : γ 0 = γ 1)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ w)
    {L : ℝ → ℂ} (hL : ContinuousOn L (Icc (0 : ℝ) 1))
    (hL_exp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = γ t - w)
    {m : ℤ} (hm : L 1 - L 0 = (m : ℂ) * (2 * π * Complex.I)) :
    loopWind γ w = m := by
  have hspec := loopWind_spec hγ hclosed hne hL hL_exp
  have heq : (loopWind γ w : ℂ) * (2 * π * Complex.I) = (m : ℂ) * (2 * π * Complex.I) :=
    hspec.symm.trans hm
  have h2piI : (2 * π * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  exact_mod_cast mul_right_cancel₀ h2piI heq

public lemma loopWind_eq_of_dist_lt {γ : ℝ → ℂ} {w w' : ℂ}
    (hγ : ContinuousOn γ (Icc (0 : ℝ) 1)) (hclosed : γ 0 = γ 1)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ w)
    (hdist : ∀ t ∈ Icc (0 : ℝ) 1, ‖w' - w‖ < ‖γ t - w‖) :
    loopWind γ w' = loopWind γ w := by
  have hne' : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ w' := by
    intro t ht heq
    have h1 := hdist t ht
    rw [heq] at h1
    exact lt_irrefl _ h1
  obtain ⟨L, hL_cont, hL_exp⟩ := exists_continuousOn_exp_lift (hγ.sub continuousOn_const)
    (fun t ht ↦ sub_ne_zero.mpr (hne t ht))
  let L' : ℝ → ℂ := fun t ↦ L t + Complex.log ((γ t - w') / (γ t - w))
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, (γ t - w') / (γ t - w) ∈ Complex.slitPlane := by
    intro t ht
    apply mem_slitPlane_of_norm_sub_one_lt_one
    have hgw : γ t - w ≠ 0 := sub_ne_zero.mpr (hne t ht)
    have hsub : (γ t - w') / (γ t - w) - 1 = -(w' - w) / (γ t - w) := by
      field_simp [hgw]; ring
    rw [hsub, norm_div, norm_neg]
    exact (div_lt_one (norm_pos_iff.mpr hgw)).mpr (hdist t ht)
  have hL'_cont : ContinuousOn L' (Icc (0 : ℝ) 1) := by
    refine hL_cont.add fun t ht ↦ ?_
    have hdiv : ContinuousWithinAt (fun s ↦ (γ s - w') / (γ s - w)) (Icc (0 : ℝ) 1) t :=
      ((hγ t ht).sub continuousWithinAt_const).div ((hγ t ht).sub continuousWithinAt_const)
        (sub_ne_zero.mpr (hne t ht))
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.log) (continuousAt_clog (hslit t ht)) hdiv
  have hL'_exp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L' t) = γ t - w' := by
    intro t ht
    have hgw : γ t - w ≠ 0 := sub_ne_zero.mpr (hne t ht)
    have hgw' : γ t - w' ≠ 0 := sub_ne_zero.mpr (hne' t ht)
    simp only [L', Complex.exp_add, hL_exp t ht, Complex.exp_log (div_ne_zero hgw' hgw)]
    exact mul_div_cancel₀ _ hgw
  have hL'_diff : L' 1 - L' 0 = L 1 - L 0 := by
    simp only [L', hclosed]
    ring
  refine loopWind_eq_of_lift hγ hclosed hne' hL'_cont hL'_exp ?_
  rw [hL'_diff]
  exact loopWind_spec hγ hclosed hne hL_cont hL_exp

public theorem loopWind_eq_of_isPreconnected {γ : ℝ → ℂ} {S : Set ℂ}
    (hγ : ContinuousOn γ (Icc (0 : ℝ) 1)) (hclosed : γ 0 = γ 1)
    (hS_sub : S ⊆ (γ '' Icc (0 : ℝ) 1)ᶜ) (hS_conn : IsPreconnected S)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S) :
    loopWind γ w₁ = loopWind γ w₂ := by
  have hopen_eq : ∀ m : ℤ, IsOpen {w ∈ (γ '' Icc (0 : ℝ) 1)ᶜ | loopWind γ w = m} := by
    intro m
    rw [Metric.isOpen_iff]
    rintro w ⟨hw_not, hwm⟩
    have hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ w := fun t ht heq ↦ hw_not ⟨t, ht, heq⟩
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr zero_le_one) (hγ.sub continuousOn_const).norm
    set ε : ℝ := ‖γ t₀ - w‖
    have hε : 0 < ε := norm_pos_iff.mpr (sub_ne_zero.mpr (hne t₀ ht₀))
    refine ⟨ε, hε, fun w' hw' ↦ ?_⟩
    have hdist : ∀ t ∈ Icc (0 : ℝ) 1, ‖w' - w‖ < ‖γ t - w‖ := fun t ht ↦
      lt_of_lt_of_le (by simpa [Complex.dist_eq] using hw') (hmin ht)
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact lt_irrefl _ (hdist t ht)
    · rw [loopWind_eq_of_dist_lt hγ hclosed hne hdist, hwm]
  let U₁ : Set ℂ := {w ∈ (γ '' Icc (0 : ℝ) 1)ᶜ | loopWind γ w = loopWind γ w₁}
  let U₂ : Set ℂ := ⋃ m : ℤ, if m = loopWind γ w₁ then ∅
    else {w ∈ (γ '' Icc (0 : ℝ) 1)ᶜ | loopWind γ w = m}
  have hU₁_open : IsOpen U₁ := hopen_eq (loopWind γ w₁)
  have hU₂_open : IsOpen U₂ := isOpen_iUnion fun m ↦ by
    split_ifs
    · exact isOpen_empty
    · exact hopen_eq m
  have hcov : S ⊆ U₁ ∪ U₂ := by
    intro w hw
    by_cases hmw : loopWind γ w = loopWind γ w₁
    · exact Or.inl ⟨hS_sub hw, hmw⟩
    · right
      refine mem_iUnion.mpr ⟨loopWind γ w, ?_⟩
      simp only [hmw, ↓reduceIte]
      exact ⟨hS_sub hw, rfl⟩
  have hdisj : (S ∩ (U₁ ∩ U₂)).Nonempty → False := by
    rintro ⟨w, _, ⟨_, h1⟩, h2⟩
    obtain ⟨m, hm⟩ := mem_iUnion.mp h2
    split_ifs at hm with hmeq
    · exact hm
    · exact hmeq (hm.2.symm.trans h1)
  have hw1_U1 : w₁ ∈ U₁ := ⟨hS_sub hw₁, rfl⟩
  have hnot2 : ¬ (S ∩ U₂).Nonempty := fun h2 ↦
    hdisj (hS_conn U₁ U₂ hU₁_open hU₂_open hcov ⟨w₁, ⟨hw₁, hw1_U1⟩⟩ h2)
  have hsub1 : S ⊆ U₁ := fun w hw ↦ (hcov hw).resolve_right (fun hw2 ↦ hnot2 ⟨w, hw, hw2⟩)
  exact (hsub1 hw₂).2.symm


public theorem loopWind_eq_zero_of_norm_gt {γ : ℝ → ℂ} {w : ℂ}
    (hγ : ContinuousOn γ (Icc (0 : ℝ) 1)) (hclosed : γ 0 = γ 1)
    (hgt : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ < ‖w‖) :
    loopWind γ w = 0 := by
  have hw0 : w ≠ 0 := by
    intro hw
    have := hgt 0 ⟨le_rfl, zero_le_one⟩
    rw [hw, norm_zero] at this
    exact not_lt_of_ge (norm_nonneg _) this
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ w := by
    intro t ht heq
    have := hgt t ht
    rw [heq] at this
    exact lt_irrefl _ this
  let L : ℝ → ℂ := fun t ↦ Complex.log (-w) + Complex.log ((γ t - w) / (-w))
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, (γ t - w) / (-w) ∈ Complex.slitPlane := by
    intro t ht
    apply mem_slitPlane_of_norm_sub_one_lt_one
    have hsub : (γ t - w) / (-w) - 1 = γ t / (-w) := by field_simp [hw0]; ring
    rw [hsub, norm_div, norm_neg]
    exact (div_lt_one (norm_pos_iff.mpr hw0)).mpr (hgt t ht)
  have hL_cont : ContinuousOn L (Icc (0 : ℝ) 1) := by
    refine continuousOn_const.add fun t ht ↦ ?_
    have hdiv : ContinuousWithinAt (fun s ↦ (γ s - w) / (-w)) (Icc (0 : ℝ) 1) t :=
      ((hγ t ht).sub continuousWithinAt_const).div_const (-w)
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.log) (continuousAt_clog (hslit t ht)) hdiv
  have hL_exp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = γ t - w := by
    intro t ht
    have hnw : -w ≠ 0 := neg_ne_zero.mpr hw0
    have hgw : γ t - w ≠ 0 := sub_ne_zero.mpr (hne t ht)
    simp only [L, Complex.exp_add, Complex.exp_log hnw, Complex.exp_log (div_ne_zero hgw hnw)]
    exact mul_div_cancel₀ _ hnw
  refine loopWind_eq_of_lift hγ hclosed hne hL_cont hL_exp ?_
  simp [L, hclosed]

public theorem isBounded_connectedComponentIn_of_loopWind_ne_zero {γ : ℝ → ℂ} {w : ℂ}
    (hγ : ContinuousOn γ (Icc (0 : ℝ) 1)) (hclosed : γ 0 = γ 1)
    (hw_not : w ∉ γ '' Icc (0 : ℝ) 1) (hwind : loopWind γ w ≠ 0) :
    Bornology.IsBounded (connectedComponentIn (γ '' Icc (0 : ℝ) 1)ᶜ w) := by
  have hcomp : IsCompact (γ '' Icc (0 : ℝ) 1) := isCompact_Icc.image_of_continuousOn hγ
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : ℂ)
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun z hz ↦ ?_
  by_contra hz_not
  rw [mem_closedBall, dist_zero_right, not_le] at hz_not
  have hgt : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ < ‖z‖ := fun t ht ↦
    lt_of_le_of_lt (by simpa [mem_closedBall, dist_zero_right] using hR ⟨t, ht, rfl⟩) hz_not
  have hz0 : loopWind γ z = 0 := loopWind_eq_zero_of_norm_gt hγ hclosed hgt
  have heq := loopWind_eq_of_isPreconnected hγ hclosed
    (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn
    (mem_connectedComponentIn hw_not) hz
  exact hwind (heq.trans hz0)

public theorem odd_loopWind_zero_of_antipodal {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Icc (0 : ℝ) 1)) (hclosed : γ 0 = γ 1)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0)
    (hant : ∀ t ∈ Icc (0 : ℝ) (1 / 2), γ (t + 1 / 2) = -γ t) :
    Odd (loopWind γ 0) := by
  obtain ⟨L, hL_cont, hL_exp⟩ := exists_continuousOn_exp_lift hγ hne
  have hL_exp' : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = γ t - 0 := by
    intro t ht; simpa using hL_exp t ht
  have hhalf_sub : ∀ t ∈ Icc (0 : ℝ) (1 / 2), L (t + 1 / 2) - (L t + π * Complex.I) =
      L (1 / 2) - (L 0 + π * Complex.I) := by
    have hL1 : ContinuousOn (fun t ↦ L (t + 1 / 2)) (Icc (0 : ℝ) (1 / 2)) :=
      hL_cont.comp (continuousOn_id.add continuousOn_const)
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hL2 : ContinuousOn (fun t ↦ L t + π * Complex.I) (Icc (0 : ℝ) (1 / 2)) :=
      (hL_cont.mono (Icc_subset_Icc_right (by norm_num))).add continuousOn_const
    have hexp : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        Complex.exp (L (t + 1 / 2)) = Complex.exp (L t + π * Complex.I) := by
      intro t ht
      rw [hL_exp (t + 1 / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩, hant t ht,
        Complex.exp_add, hL_exp t ⟨ht.1, by linarith [ht.2]⟩, Complex.exp_pi_mul_I]
      ring
    simpa using exp_lift_sub_const (by norm_num : (0 : ℝ) ≤ 1 / 2) hL1 hL2 hexp
  have h12 := hhalf_sub (1 / 2) ⟨by norm_num, le_rfl⟩
  have hsum_half : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [hsum_half] at h12
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (show Complex.exp (L (1 / 2)) =
      Complex.exp (L 0 + π * Complex.I) by
    rw [hL_exp (1 / 2) ⟨by norm_num, by norm_num⟩,
      show (1 / 2 : ℝ) = 0 + 1 / 2 by norm_num, hant 0 ⟨le_rfl, by norm_num⟩,
      Complex.exp_add, hL_exp 0 ⟨le_rfl, zero_le_one⟩, Complex.exp_pi_mul_I]; ring)
  have hL_half : L (1 / 2) - L 0 = (2 * (m : ℂ) + 1) * (π * Complex.I) := by
    linear_combination hm
  have hL_one : L 1 - L (1 / 2) = (2 * (m : ℂ) + 1) * (π * Complex.I) := by
    linear_combination h12 + hL_half
  have hL_tot : L 1 - L 0 = ((2 * m + 1 : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast
    linear_combination hL_one + hL_half
  have hw_eq : loopWind γ 0 = 2 * m + 1 :=
    loopWind_eq_of_lift hγ hclosed hne hL_cont hL_exp' hL_tot
  exact ⟨m, hw_eq⟩

/-! ### 4. Injectivity of `quad c` on non-critical Yoccoz puzzle pieces & principal-nest returns -/

public theorem not_symm_of_isConnected_compl {P : Set ℂ}
    (hP_open : IsOpen P) (hP_conn : IsConnected P) (hP_bdd : Bornology.IsBounded P)
    (hPc_conn : IsConnected Pᶜ) (h0 : (0 : ℂ) ∉ P) (hsym : ∀ z ∈ P, -z ∈ P) : False := by
  obtain ⟨z, hzP⟩ := hP_conn.nonempty
  have hpath_conn : IsPathConnected P := hP_open.isConnected_iff_isPathConnected.mp hP_conn
  obtain ⟨p, hp_mem⟩ := hpath_conn.joinedIn z hzP (-z) (hsym z hzP)
  let γ : ℝ → ℂ := fun t ↦
    if ht : t ≤ 1 / 2 then
      p ⟨max 0 (min 1 (2 * t)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    else
      -p ⟨max 0 (min 1 (2 * t - 1)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hγ_left : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)),
      γ t = p ⟨2 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩ := by
    intro t ht
    simp only [γ, ht.2, ↓reduceDIte]
    apply congrArg p
    apply Subtype.ext
    simp [min_eq_right (by linarith [ht.2] : 2 * t ≤ 1),
      max_eq_right (by linarith [ht.1] : (0 : ℝ) ≤ 2 * t)]
  have hγ_right : ∀ (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1),
      γ t = -p ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩ := by
    intro t ht
    by_cases hteq : t = 1 / 2
    · subst hteq
      rw [hγ_left (1 / 2) ⟨by norm_num, le_rfl⟩]
      have h1 : (⟨2 * (1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
      have h0' : (⟨2 * (1 / 2 : ℝ) - 1, ⟨by norm_num, by norm_num⟩⟩ : unitInterval) = 0 := Subtype.ext (by norm_num)
      rw [h1, h0', p.target, p.source]
    · have hgt : ¬ t ≤ 1 / 2 := not_le.mpr (lt_of_le_of_ne ht.1 (Ne.symm hteq))
      simp only [γ, hgt, ↓reduceDIte]
      congr 1
      apply congrArg p
      apply Subtype.ext
      simp [min_eq_right (by linarith [ht.2] : 2 * t - 1 ≤ 1),
        max_eq_right (by linarith [ht.1] : (0 : ℝ) ≤ 2 * t - 1)]
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := by
    have hunion : Icc (0 : ℝ) 1 = Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2 : ℝ) 1 :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · have h1 : ContinuousOn (fun t : ℝ ↦
          p ⟨max 0 (min 1 (2 * t)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩)
          (Icc (0 : ℝ) (1 / 2)) :=
        p.continuous.continuousOn.comp
          (Continuous.subtype_mk (continuous_const.max (continuous_const.min (continuous_const.mul continuous_id))) _).continuousOn
          (fun _ _ ↦ mem_univ _)
      exact h1.congr fun t ht ↦ by simp only [γ, ht.2, ↓reduceDIte]
    · have h2 : ContinuousOn (fun t : ℝ ↦
          -p ⟨max 0 (min 1 (2 * t - 1)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩)
          (Icc (1 / 2 : ℝ) 1) :=
        (p.continuous.neg).continuousOn.comp
          (Continuous.subtype_mk (continuous_const.max (continuous_const.min ((continuous_const.mul continuous_id).sub continuous_const))) _).continuousOn
          (fun _ _ ↦ mem_univ _)
      refine h2.congr fun t ht ↦ ?_
      rw [hγ_right t ht]
      congr 1
      apply congrArg p
      apply Subtype.ext
      simp [min_eq_right (by linarith [ht.2] : 2 * t - 1 ≤ 1),
        max_eq_right (by linarith [ht.1] : (0 : ℝ) ≤ 2 * t - 1)]
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ P := by
    intro t ht
    by_cases htle : t ≤ 1 / 2
    · rw [hγ_left t ⟨ht.1, htle⟩]
      exact hp_mem _
    · rw [hγ_right t ⟨(not_le.mp htle).le, ht.2⟩]
      exact hsym _ (hp_mem _)
  have hγ_closed : γ 0 = γ 1 := by
    rw [hγ_left 0 ⟨le_rfl, by norm_num⟩, hγ_right 1 ⟨by norm_num, le_rfl⟩]
    have h0' : (⟨2 * (0 : ℝ), ⟨by norm_num, by norm_num⟩⟩ : unitInterval) = 0 := Subtype.ext (by norm_num)
    have h1' : (⟨2 * (1 : ℝ) - 1, ⟨by norm_num, by norm_num⟩⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
    rw [h0', h1', p.source, p.target, neg_neg]
  have hγ_ant : ∀ t ∈ Icc (0 : ℝ) (1 / 2), γ (t + 1 / 2) = -γ t := by
    intro t ht
    rw [hγ_left t ht, hγ_right (t + 1 / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    congr 1
    apply congrArg p
    apply Subtype.ext
    ring
  have hγ_ne0 : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0 := fun t ht h0' ↦ h0 (h0' ▸ hγ_mem t ht)
  have hodd : Odd (loopWind γ 0) :=
    odd_loopWind_zero_of_antipodal hγ_cont hγ_closed hγ_ne0 hγ_ant
  have hwind_ne : loopWind γ 0 ≠ 0 := by
    rintro h0'
    obtain ⟨m, hm⟩ := hodd
    omega
  have h0_not : (0 : ℂ) ∉ γ '' Icc (0 : ℝ) 1 := by
    rintro ⟨t, ht, h0'⟩; exact hγ_ne0 t ht h0'
  have hbdd_cc : Bornology.IsBounded (connectedComponentIn (γ '' Icc (0 : ℝ) 1)ᶜ 0) :=
    isBounded_connectedComponentIn_of_loopWind_ne_zero hγ_cont hγ_closed h0_not hwind_ne
  have hPc_sub : Pᶜ ⊆ (γ '' Icc (0 : ℝ) 1)ᶜ := by
    rintro y hy ⟨t, ht, rfl⟩
    exact hy (hγ_mem t ht)
  have hPc_in_cc : Pᶜ ⊆ connectedComponentIn (γ '' Icc (0 : ℝ) 1)ᶜ 0 :=
    hPc_conn.isPreconnected.subset_connectedComponentIn h0 hPc_sub
  have hPc_bdd : Bornology.IsBounded Pᶜ := hbdd_cc.subset hPc_in_cc
  have huniv_bdd : Bornology.IsBounded (univ : Set ℂ) := by
    rw [← union_compl_self P]
    exact hP_bdd.union hPc_bdd
  obtain ⟨M, hM⟩ := huniv_bdd.subset_closedBall (0 : ℂ)
  have hbig : ((max M 0 + 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) M := hM (mem_univ _)
  rw [mem_closedBall, dist_zero_right, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hbig
  linarith [le_max_left M 0]

/-- Injectivity of `quad c` on every non-critical depth-`n` (`n ≥ 1`) Yoccoz puzzle piece. -/
public theorem injOn_quad_yoccozPiece_of_zero_not_mem {c : ℂ} {angles : Finset ℂ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1) (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles)
    {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) {x : ℂ}
    (hx : x ∈ yoccozCut c angles R n)
    (h0 : (0 : ℂ) ∉ yoccozPiece c angles R n x) :
    InjOn (quad c) (yoccozPiece c angles R n x) := by
  intro z₁ hz₁ z₂ hz₂ hq
  have hsq_eq : z₁ ^ 2 = z₂ ^ 2 := by simpa [quad] using hq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
  · exact heq
  · exfalso
    set P := yoccozPiece c angles R n x
    have hP_open : IsOpen P := isOpen_yoccozPiece h hang R n x
    have hP_conn : IsConnected P := ⟨⟨x, mem_puzzlePiece_self hx⟩, isPreconnected_connectedComponentIn⟩
    have hP_bdd : Bornology.IsBounded P := isBounded_yoccozPiece c angles R n x
    have hPc_conn : IsConnected Pᶜ := isConnected_compl_yoccozPiece h hang hR n x
    have hsym : ∀ z ∈ P, -z ∈ P := by
      have himg_sub : Neg.neg '' P ⊆ yoccozCut c angles R n := by
        rintro _ ⟨y, hy, rfl⟩
        exact neg_mem_yoccozCut h hang hsq hn (puzzlePiece_subset_cut _ _ _ n x hy)
      have himg_conn : IsPreconnected (Neg.neg '' P) :=
        isPreconnected_connectedComponentIn.image _ continuous_neg.continuousOn
      have hmeet : z₂ ∈ Neg.neg '' P := ⟨z₁, hz₁, by rw [hneg, neg_neg]⟩
      have hsub_cc : Neg.neg '' P ⊆ connectedComponentIn (yoccozCut c angles R n) z₂ :=
        himg_conn.subset_connectedComponentIn hmeet himg_sub
      have hP_eq : connectedComponentIn (yoccozCut c angles R n) z₂ = P :=
        (connectedComponentIn_eq hz₂).symm
      rw [hP_eq] at hsub_cc
      intro z hz
      exact hsub_cc ⟨z, hz, rfl⟩
    exact not_symm_of_isConnected_compl hP_open hP_conn hP_bdd hPc_conn h0 hsym

/-- Iterated injectivity of `(quad c)^[m]` on a depth-`n` Yoccoz puzzle piece whose forward
orbit of pieces stays off `0` for `0 ≤ j < m` (with `m ≤ n`). -/
public theorem injOn_iter_quad_yoccozPiece_of_orbit_zero_not_mem {c : ℂ} {angles : Finset ℂ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1) (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles)
    {R : ℝ} (hR : 0 < R) :
    ∀ m : ℕ, ∀ n : ℕ, m ≤ n → ∀ x ∈ yoccozCut c angles R n,
      (∀ j < m, (0 : ℂ) ∉ yoccozPiece c angles R (n - j) ((quad c)^[j] x)) →
      InjOn ((quad c)^[m]) (yoccozPiece c angles R n x) := by
  intro m
  induction m with
  | zero =>
    intro _ _ _ _ _
    simp [InjOn]
  | succ m ih =>
    intro n hmn x hx hcrit
    have hn1 : 1 ≤ n := by omega
    have h0_cur : (0 : ℂ) ∉ yoccozPiece c angles R n x := by
      simpa using hcrit 0 (Nat.zero_lt_succ m)
    have hinj_step : InjOn (quad c) (yoccozPiece c angles R n x) :=
      injOn_quad_yoccozPiece_of_zero_not_mem h hang hsq hR hn1 hx h0_cur
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hmap : MapsTo (quad c) (yoccozPiece c angles R (n' + 1) x)
        (yoccozPiece c angles R n' (quad c x)) :=
      mapsTo_quad_yoccozPiece hx
    have hqx : quad c x ∈ yoccozCut c angles R n' :=
      puzzlePiece_subset_cut _ _ _ n' (quad c x) (hmap (mem_puzzlePiece_self hx))
    have hinj_rest : InjOn ((quad c)^[m]) (yoccozPiece c angles R n' (quad c x)) := by
      refine ih n' (by omega) (quad c x) hqx fun j hj ↦ ?_
      have hsub_eq : n' + 1 - (j + 1) = n' - j := by omega
      have hiter_eq : (quad c)^[j + 1] x = (quad c)^[j] (quad c x) :=
        Function.iterate_succ_apply (quad c) j x
      have hc := hcrit (j + 1) (by omega)
      rwa [hsub_eq, hiter_eq] at hc
    intro z₁ hz₁ z₂ hz₂ hfeq
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at hfeq
    exact hinj_step hz₁ hz₂ (hinj_rest (hmap hz₁) (hmap hz₂) hfeq)

/-- Complete discharge of `hinj` for the concrete Yoccoz principal-nest return:
`(quad c)^[r_{k+1} - 1]` is injective on `quad c '' U_k`. -/
public theorem injOn_iter_quad_image_yoccozPrincipalSubpiece {c : ℂ} {angles : Finset ℂ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1) (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles)
    {R : ℝ} (hR : 0 < R) {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1))) :
    InjOn ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1) - 1])
      (quad c '' yoccozPrincipalSubpiece c angles R d₀ k) := by
  set dk := yoccozPrincipalDepth c angles R d₀ k
  set rk := yoccozPrincipalReturnTime c angles R d₀ k
  set r1 := yoccozPrincipalReturnTime c angles R d₀ (k + 1)
  have hr1_pos : 1 ≤ r1 := returnTime_pos hrec_succ
  have hrk_le : rk ≤ r1 := principalReturnTime_mono (Nat.le_succ k) hrec_succ
  set m := r1 - 1
  have hdepth : dk + r1 = (dk + m) + 1 := by omega
  have hcut' : (0 : ℂ) ∈ yoccozCut c angles R ((dk + m) + 1) := by rwa [← hdepth]
  have hmap_q : MapsTo (quad c) (yoccozPrincipalSubpiece c angles R d₀ k)
      (yoccozPiece c angles R (dk + m) (quad c 0)) := by
    change MapsTo (quad c) (yoccozPiece c angles R (dk + r1) 0) _
    rw [hdepth]
    exact mapsTo_quad_yoccozPiece hcut'
  have hqc_cut : quad c 0 ∈ yoccozCut c angles R (dk + m) :=
    puzzlePiece_subset_cut _ _ _ (dk + m) (quad c 0)
      (hmap_q (mem_puzzlePiece_self hcut))
  have hinj_piece : InjOn ((quad c)^[m]) (yoccozPiece c angles R (dk + m) (quad c 0)) := by
    refine injOn_iter_quad_yoccozPiece_of_orbit_zero_not_mem h hang hsq hR m (dk + m)
      (Nat.le_add_left m dk) (quad c 0) hqc_cut fun j hj h0_in ↦ ?_
    have hiter : (quad c)^[j] (quad c 0) = (quad c)^[j + 1] 0 :=
      (Function.iterate_succ_apply (quad c) j 0).symm
    rw [hiter] at h0_in
    have hsub_eq : dk + m - j = dk + r1 - (j + 1) := by omega
    rw [hsub_eq] at h0_in
    have hfj_mem_self : (quad c)^[j + 1] 0 ∈ yoccozPiece c angles R (dk + r1 - (j + 1)) ((quad c)^[j + 1] 0) :=
      mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R) (by omega) hcut
        (mem_connectedComponentIn hcut)
    by_cases hcase : j + 1 ≤ r1 - rk
    · have hdepth_le : dk + rk ≤ dk + r1 - (j + 1) := by omega
      have hnest := yoccozPiece_nested c angles R hdepth_le ((quad c)^[j + 1] 0)
      have h0_in1 : (0 : ℂ) ∈ yoccozPiece c angles R (dk + rk) ((quad c)^[j + 1] 0) := hnest h0_in
      have h0_cut1 : (0 : ℂ) ∈ yoccozCut c angles R (dk + rk) :=
        puzzleCut_antitone _ _ _ (by omega) hcut
      have h0_Y1 : (0 : ℂ) ∈ yoccozPiece c angles R (dk + rk) 0 := mem_connectedComponentIn h0_cut1
      have heq : yoccozPiece c angles R (dk + rk) ((quad c)^[j + 1] 0) =
          yoccozPiece c angles R (dk + rk) 0 := by
        rcases yoccozPiece_laminar c angles R (dk + rk) ((quad c)^[j + 1] 0) 0 with h_eq | hdisj
        · exact h_eq
        · exact False.elim ((Set.disjoint_left.mp hdisj) h0_in1 h0_Y1)
      have hfj_Y1 : (quad c)^[j + 1] 0 ∈ yoccozPrincipalPiece c angles R d₀ (k + 1) := by
        change (quad c)^[j + 1] 0 ∈ yoccozPiece c angles R (dk + rk) 0
        rw [← heq]
        exact hnest hfj_mem_self
      have hle_r1 : r1 ≤ j + 1 := returnTime_le (by omega) hfj_Y1
      omega
    · set u := r1 - (j + 1)
      have hu1 : 1 ≤ u := by omega
      have hurk : u < rk := by omega
      have hdepth_u : dk + r1 - (j + 1) = dk + u := by omega
      rw [hdepth_u] at h0_in hfj_mem_self
      have h0_cut_u : (0 : ℂ) ∈ yoccozCut c angles R (dk + u) :=
        puzzleCut_antitone _ _ _ (by omega) hcut
      have h0_Pu : (0 : ℂ) ∈ yoccozPiece c angles R (dk + u) 0 := mem_connectedComponentIn h0_cut_u
      have heq_u : yoccozPiece c angles R (dk + u) ((quad c)^[j + 1] 0) =
          yoccozPiece c angles R (dk + u) 0 := by
        rcases yoccozPiece_laminar c angles R (dk + u) ((quad c)^[j + 1] 0) 0 with h_eq | hdisj
        · exact h_eq
        · exact False.elim ((Set.disjoint_left.mp hdisj) h0_in h0_Pu)
      have hfj_Pu : (quad c)^[j + 1] 0 ∈ yoccozPiece c angles R (dk + u) 0 := by
        rw [← heq_u]; exact hfj_mem_self
      have hmap_u := mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R)
        (Nat.le_add_left u dk) h0_cut_u hfj_Pu
      rw [Nat.add_sub_cancel] at hmap_u
      have hcomp_u : (quad c)^[u] ((quad c)^[j + 1] 0) = (quad c)^[r1] 0 := by
        rw [← Function.iterate_add_apply]
        congr 1; omega
      rw [hcomp_u] at hmap_u
      have hret_Yk : (quad c)^[r1] 0 ∈ yoccozPiece c angles R dk 0 :=
        principalPiece_antitone _ _ _ _ _ (Nat.le_succ k) (firstReturn_mem hrec_succ)
      have heq_dk : yoccozPiece c angles R dk ((quad c)^[u] 0) = yoccozPiece c angles R dk 0 := by
        rcases yoccozPiece_laminar c angles R dk ((quad c)^[u] 0) 0 with h_eq | hdisj
        · exact h_eq
        · exact False.elim ((Set.disjoint_left.mp hdisj) hmap_u hret_Yk)
      have hfu_mem : (quad c)^[u] 0 ∈ yoccozPiece c angles R dk ((quad c)^[u] 0) := by
        have hm := mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R)
          (Nat.le_add_left u dk) h0_cut_u h0_Pu
        rwa [Nat.add_sub_cancel] at hm
      have hfu_Yk : (quad c)^[u] 0 ∈ yoccozPrincipalPiece c angles R d₀ k := by
        change (quad c)^[u] 0 ∈ yoccozPiece c angles R dk 0
        rw [← heq_dk]; exact hfu_mem
      have hle_rk : rk ≤ u := returnTime_le (by omega) hfu_Yk
      omega
  exact hinj_piece.mono hmap_q.image_subset

/-! ### 5. General antipodal C¹ double-lifting (`hlift2`) and combined principal-nest recurrence -/

public theorem exists_hasDerivAt_exp_lift_periodic {c : ℂ} {γ' : ℝ → ℂ}
    (hper : ∀ t : ℝ, γ' (t + 1) = γ' t)
    (hne : ∀ t : ℝ, γ' t ≠ c)
    (hdiff : ∀ t : ℝ, HasDerivAt γ' (deriv γ' t) t)
    (hcont_d : Continuous (deriv γ')) :
    ∃ L : ℝ → ℂ,
      (∀ t : ℝ, Complex.exp (L t) = γ' t - c) ∧
      (∀ t : ℝ, HasDerivAt L (deriv γ' t / (γ' t - c)) t) ∧
      (∀ t : ℝ, L (t + 1) - L t = (loopWind γ' c : ℂ) * (2 * π * Complex.I)) := by
  have hcont_γ' : Continuous γ' := continuous_iff_continuousAt.mpr fun t ↦ (hdiff t).continuousAt
  let q : ℝ → ℂ := fun s ↦ deriv γ' s / (γ' s - c)
  have hq_cont : Continuous q :=
    hcont_d.div (hcont_γ'.sub continuous_const) (fun s ↦ sub_ne_zero.mpr (hne s))
  let L : ℝ → ℂ := fun t ↦ Complex.log (γ' 0 - c) + ∫ s in (0 : ℝ)..t, q s
  have hL_deriv : ∀ t : ℝ, HasDerivAt L (q t) t := fun t ↦ by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hq_cont.intervalIntegrable 0 t) (hq_cont.stronglyMeasurableAtFilter _ _) hq_cont.continuousAt
    simpa [L] using h1.const_add (Complex.log (γ' 0 - c))
  have hL_exp : ∀ t : ℝ, Complex.exp (L t) = γ' t - c := by
    let F : ℝ → ℂ := fun t ↦ (γ' t - c) * Complex.exp (-L t)
    have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := by
      intro t
      have h1 : HasDerivAt (fun s ↦ γ' s - c) (deriv γ' t) t := (hdiff t).sub_const c
      have h2 : HasDerivAt (fun s ↦ Complex.exp (-L s)) (Complex.exp (-L t) * (-q t)) t :=
        (Complex.hasDerivAt_exp (-L t)).comp t (hL_deriv t).neg
      have h3 := h1.mul h2
      have hzero : deriv γ' t * Complex.exp (-L t) +
          (γ' t - c) * (Complex.exp (-L t) * -q t) = 0 := by
        simp only [q]
        have hgc : γ' t - c ≠ 0 := sub_ne_zero.mpr (hne t)
        field_simp [hgc]
        ring
      rwa [hzero] at h3
    have hF_const : ∀ t : ℝ, F t = F 0 := fun t ↦
      is_const_of_deriv_eq_zero (fun s ↦ (hF_deriv s).differentiableAt)
        (fun s ↦ (hF_deriv s).deriv) t 0
    have hF0 : F 0 = 1 := by
      simp only [F, L, intervalIntegral.integral_same, add_zero, Complex.exp_neg,
        Complex.exp_log (sub_ne_zero.mpr (hne 0))]
      exact mul_inv_cancel₀ (sub_ne_zero.mpr (hne 0))
    intro t
    have hFt : (γ' t - c) * Complex.exp (-L t) = 1 := (hF_const t).trans hF0
    calc Complex.exp (L t) = (γ' t - c) * Complex.exp (-L t) * Complex.exp (L t) := by
          rw [hFt, one_mul]
      _ = γ' t - c := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hd_per : ∀ t : ℝ, deriv γ' (t + 1) = deriv γ' t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ γ' (s + 1)) (deriv γ' (t + 1)) t := by
      simpa [Function.comp_def] using (hdiff (t + 1)).scomp t ((hasDerivAt_id' t).add_const (1 : ℝ))
    have heq : (fun s ↦ γ' (s + 1)) = γ' := funext hper
    rw [heq] at h1
    exact h1.deriv.symm.trans (hdiff t).deriv
  have hL_per : ∀ t : ℝ, L (t + 1) - L t = L 1 - L 0 := by
    let G : ℝ → ℂ := fun t ↦ L (t + 1) - L t
    have hG_deriv : ∀ t : ℝ, HasDerivAt G 0 t := by
      intro t
      have h1 : HasDerivAt (fun s ↦ L (s + 1)) (q (t + 1)) t := by
        simpa [Function.comp_def] using (hL_deriv (t + 1)).scomp t ((hasDerivAt_id' t).add_const (1 : ℝ))
      have h2 := h1.sub (hL_deriv t)
      have hq_per : q (t + 1) = q t := by simp [q, hd_per t, hper t]
      rw [hq_per, sub_self] at h2
      exact h2
    intro t
    simpa [G] using is_const_of_deriv_eq_zero (fun s ↦ (hG_deriv s).differentiableAt)
      (fun s ↦ (hG_deriv s).deriv) t 0
  have hL_cont : ContinuousOn L (Icc (0 : ℝ) 1) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hL_deriv t).continuousAt).continuousOn
  have hclosed : γ' 0 = γ' 1 := by simpa using (hper 0).symm
  have hwind := loopWind_spec hcont_γ'.continuousOn hclosed (fun t _ ↦ hne t) hL_cont
    (fun t _ ↦ hL_exp t)
  exact ⟨L, hL_exp, hL_deriv, fun t ↦ (hL_per t).trans hwind⟩

public theorem exists_antipodal_double_lift_quad {c : ℂ} {A K : Set ℂ}
    (hA0 : (0 : ℂ) ∉ A) (hAsym : ∀ z ∈ A, -z ∈ A)
    (hK_conn : IsConnected K) (h0K : (0 : ℂ) ∈ K) (hKA : Disjoint K A)
    {γ' : ℝ → ℂ} (hper : ∀ t : ℝ, γ' (t + 1) = γ' t)
    (hmem : ∀ t : ℝ, γ' t ∈ quad c '' A)
    (hdiff : ∀ t : ℝ, HasDerivAt γ' (deriv γ' t) t)
    (hcont_d : Continuous (deriv γ'))
    (hodd : Odd (loopWind γ' c)) :
    ∃ γ ∈ enclosingCurves A K,
      Measurable γ ∧ Measurable (deriv γ) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, γ (t / 2) ∈ A ∧ γ (t / 2 + 1 / 2) = -γ (t / 2) ∧ γ (t / 2 + 1 / 2) ∈ A) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, quad c (γ (t / 2)) = γ' t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        ‖deriv γ' t‖ = ‖2 * γ (t / 2)‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2)‖) ∧
        ‖deriv γ' t‖ = ‖2 * γ (t / 2 + 1 / 2)‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2 + 1 / 2)‖)) := by
  have hne : ∀ t : ℝ, γ' t ≠ c := by
    intro t heq
    obtain ⟨z, hzA, hqz⟩ := hmem t
    have hz2 : z ^ 2 = 0 := by
      have : z ^ 2 + c = c := hqz.trans heq
      linear_combination this
    exact hA0 ((sq_eq_zero_iff.mp hz2) ▸ hzA)
  obtain ⟨L, hL_exp, hL_deriv, hL_per⟩ :=
    exists_hasDerivAt_exp_lift_periodic hper hne hdiff hcont_d
  let α : ℝ → ℂ := fun t ↦ Complex.exp (L t / 2)
  let γ : ℝ → ℂ := fun s ↦ α (2 * s)
  have hα_sq : ∀ t : ℝ, (α t) ^ 2 = γ' t - c := fun t ↦ by
    simp only [α, sq, ← Complex.exp_add, add_halves, hL_exp t]
  have hα_quad : ∀ t : ℝ, quad c (α t) = γ' t := fun t ↦ by
    unfold quad; rw [hα_sq t]; ring
  have hα_ne0 : ∀ t : ℝ, α t ≠ 0 := fun t ↦ Complex.exp_ne_zero _
  have hα_mem : ∀ t : ℝ, α t ∈ A := by
    intro t
    obtain ⟨z, hzA, hqz⟩ := hmem t
    have hsq_eq : (α t) ^ 2 = z ^ 2 := by
      have : quad c (α t) = quad c z := (hα_quad t).trans hqz.symm
      simpa [quad] using this
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
    · exact heq ▸ hzA
    · exact hneg ▸ hAsym z hzA
  have hα_ant : ∀ t : ℝ, α (t + 1) = -α t := by
    intro t
    obtain ⟨m, hm⟩ := hodd
    have hstep : L (t + 1) / 2 = L t / 2 + ((m : ℂ) * (2 * π * Complex.I) + π * Complex.I) := by
      have h1 := hL_per t
      rw [hm] at h1
      push_cast at h1
      linear_combination h1 / 2
    simp only [α, hstep, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    ring
  have hγ_ant : ∀ s : ℝ, γ (s + 1 / 2) = -γ s := fun s ↦ by
    simp only [γ]
    have : 2 * (s + 1 / 2) = 2 * s + 1 := by ring
    rw [this, hα_ant]
  have hγ_closed : γ 0 = γ 1 := by
    have h1 := hγ_ant (1 / 2)
    have h2 := hγ_ant 0
    have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [hsum] at h1
    rw [zero_add] at h2
    rw [h1, h2, neg_neg]
  have hγ_mem : ∀ s : ℝ, γ s ∈ A := fun s ↦ hα_mem (2 * s)
  have hα_deriv : ∀ t : ℝ, HasDerivAt α (deriv γ' t / (2 * α t)) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ L s / 2) ((deriv γ' t / (γ' t - c)) / 2) t :=
      (hL_deriv t).div_const 2
    have h2 := (Complex.hasDerivAt_exp (L t / 2)).comp t h1
    have hval : α t * ((deriv γ' t / (γ' t - c)) / 2) = deriv γ' t / (2 * α t) := by
      have hne1 : α t ≠ 0 := hα_ne0 t
      rw [← hα_sq t]
      field_simp [hne1]
    rwa [hval] at h2
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (deriv γ' (2 * s) / α (2 * s)) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s := by
      simpa using (hasDerivAt_id' s).const_mul (2 : ℝ)
    have h2 : HasDerivAt γ ((2 : ℝ) • (deriv γ' (2 * s) / (2 * α (2 * s)))) s :=
      (hα_deriv (2 * s)).scomp s h1
    have hval : (2 : ℝ) • (deriv γ' (2 * s) / (2 * α (2 * s))) = deriv γ' (2 * s) / α (2 * s) := by
      rw [Complex.real_smul]
      have hne1 : α (2 * s) ≠ 0 := hα_ne0 (2 * s)
      field_simp [hne1]
      push_cast; ring
    rwa [hval] at h2
  have hγ_deriv_eq : ∀ s : ℝ, deriv γ s = deriv γ' (2 * s) / α (2 * s) :=
    fun s ↦ (hγ_deriv s).deriv
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ_deriv s).continuousAt
  have hα_cont : Continuous α := continuous_iff_continuousAt.mpr fun t ↦ (hα_deriv t).continuousAt
  have hγ_dcont : Continuous (deriv γ) := by
    have heq : deriv γ = fun s ↦ deriv γ' (2 * s) / α (2 * s) := funext hγ_deriv_eq
    rw [heq]
    exact (hcont_d.comp (continuous_const.mul continuous_id)).div
      (hα_cont.comp (continuous_const.mul continuous_id)) (fun s ↦ hα_ne0 (2 * s))
  have hγ_enc : γ ∈ enclosingCurves A K := by
    refine enclosingCurve_of_separates_infty
      (fun _ ⟨s, _, hs⟩ ↦ hs ▸ hγ_mem s)
      hγ_closed
      (fun s _ ↦ by rw [hγ_deriv_eq s]; exact hγ_deriv s)
      hγ_dcont.continuousOn ?_
    have hγ_ne0 : ∀ s ∈ Icc (0 : ℝ) 1, γ s ≠ 0 := fun s _ ↦ hα_ne0 (2 * s)
    have hodd0 : Odd (loopWind γ 0) :=
      odd_loopWind_zero_of_antipodal hγ_cont.continuousOn hγ_closed hγ_ne0 (fun s _ ↦ hγ_ant s)
    have hwind0 : loopWind γ 0 ≠ 0 := by
      intro h0'; obtain ⟨m, hm⟩ := hodd0; omega
    have h0_not : (0 : ℂ) ∉ γ '' Icc (0 : ℝ) 1 := by
      rintro ⟨s, hs, h0'⟩; exact hγ_ne0 s hs h0'
    have hbdd0 : Bornology.IsBounded (connectedComponentIn (γ '' Icc (0 : ℝ) 1)ᶜ 0) :=
      isBounded_connectedComponentIn_of_loopWind_ne_zero hγ_cont.continuousOn hγ_closed h0_not hwind0
    have hK_sub : K ⊆ (γ '' Icc (0 : ℝ) 1)ᶜ := by
      rintro x hx ⟨s, _, rfl⟩
      exact Set.disjoint_left.mp hKA hx (hγ_mem s)
    have hK_in : K ⊆ connectedComponentIn (γ '' Icc (0 : ℝ) 1)ᶜ 0 :=
      hK_conn.isPreconnected.subset_connectedComponentIn h0K hK_sub
    intro x hx
    have heq : connectedComponentIn (γ '' Icc (0 : ℝ) 1)ᶜ x =
        connectedComponentIn (γ '' Icc (0 : ℝ) 1)ᶜ 0 :=
      (connectedComponentIn_eq (hK_in hx)).symm
    rw [heq]
    exact hbdd0
  refine ⟨γ, hγ_enc, hγ_cont.measurable, hγ_dcont.measurable, ?_, ?_, ?_⟩
  · intro t _
    exact ⟨hγ_mem (t / 2), hγ_ant (t / 2), hγ_mem (t / 2 + 1 / 2)⟩
  · intro t _
    simp only [γ]
    have : 2 * (t / 2) = t := by ring
    rw [this, hα_quad t]
  · intro t _
    have h2t : 2 * (t / 2) = t := by ring
    have h1 : ‖2 * γ (t / 2)‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2)‖) = ‖deriv γ' t‖ := by
      rw [hγ_deriv_eq (t / 2)]
      simp only [γ, h2t, norm_mul, norm_div, Complex.norm_ofNat]
      have hne1 : ‖α t‖ ≠ 0 := norm_ne_zero_iff.mpr (hα_ne0 t)
      field_simp [hne1]
    have h2 : ‖2 * γ (t / 2 + 1 / 2)‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2 + 1 / 2)‖) = ‖deriv γ' t‖ := by
      rw [hγ_ant (t / 2), hγ_deriv_eq (t / 2 + 1 / 2)]
      have h2t1 : 2 * (t / 2 + 1 / 2) = t + 1 := by ring
      have hd_per : deriv γ' (t + 1) = deriv γ' t := by
        have hd1 : HasDerivAt (fun s ↦ γ' (s + 1)) (deriv γ' (t + 1)) t := by
          simpa [Function.comp_def] using (hdiff (t + 1)).scomp t ((hasDerivAt_id' t).add_const (1 : ℝ))
        have heq : (fun s ↦ γ' (s + 1)) = γ' := funext hper
        rw [heq] at hd1
        exact hd1.deriv.symm.trans (hdiff t).deriv
      simp only [γ, h2t, h2t1, hd_per, hα_ant t, mul_neg, norm_neg, norm_mul, norm_div,
        Complex.norm_ofNat]
      have hne1 : ‖α t‖ ≠ 0 := norm_ne_zero_iff.mpr (hα_ne0 t)
      field_simp [hne1]
    exact ⟨h1.symm, h2.symm⟩

/-- Two-term principal-nest modulus recurrence discharging BOTH `hinj` and `hlift2` for any
family `Γ''` of `1`-periodic `C¹` curves whose canonical `(quad c)^[r_{k+1} - 1]`-lifts have
odd winding number around `c`. -/
public theorem two_mul_outer_add_image_inner_le_two_mul_succ_of_odd_winding
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (h0_succ2 : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 2))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1)))
    {Γ_out Γ'' : Set (ℝ → ℂ)}
    (hΓ_out : Γ_out ⊆ enclosingCurves
      (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
      (yoccozPrincipalSubpiece c angles R d₀ k))
    (hΓ'' : ∀ γ'' ∈ Γ'',
      (∀ t : ℝ, γ'' (t + 1) = γ'' t) ∧
      (∀ t : ℝ, γ'' t ∈
        (quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1)] ''
          (yoccozPrincipalSubpiece c angles R d₀ k \
            closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))) ∧
      (∀ t : ℝ, HasDerivAt γ'' (deriv γ'' t) t) ∧
      Continuous (deriv γ'') ∧
      Odd (loopWind (Function.invFunOn ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1) - 1])
        (quad c '' (yoccozPrincipalSubpiece c angles R d₀ k \
          closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))) ∘ γ'') c)) :
    2 * curveModulus
        (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
        Γ_out +
      curveModulus
        ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1)] ''
          (yoccozPrincipalSubpiece c angles R d₀ k \
            closure (yoccozPrincipalPiece c angles R d₀ (k + 2))))
        Γ'' ≤
    2 * curveModulus (yoccozPrincipalAnnulus c angles R d₀ (k + 1))
      (enclosingCurves (yoccozPrincipalAnnulus c angles R d₀ (k + 1))
        (yoccozPrincipalPiece c angles R d₀ (k + 2))) := by
  set I_open := yoccozPrincipalSubpiece c angles R d₀ k \
    closure (yoccozPrincipalPiece c angles R d₀ (k + 2))
  set r1 := yoccozPrincipalReturnTime c angles R d₀ (k + 1)
  have hr1_pos : 1 ≤ r1 := returnTime_pos hrec_succ
  have hinj_full : InjOn ((quad c)^[r1 - 1]) (quad c '' yoccozPrincipalSubpiece c angles R d₀ k) :=
    injOn_iter_quad_image_yoccozPrincipalSubpiece h hang hsq hR hcut hrec_succ
  have hinj : InjOn ((quad c)^[r1 - 1]) (quad c '' I_open) :=
    hinj_full.mono (Set.image_mono sdiff_subset)
  have hI_open : IsOpen I_open :=
    (isOpen_yoccozPrincipalSubpiece h hang R d₀ k).sdiff isClosed_closure
  have hI0 : (0 : ℂ) ∉ I_open := fun h0 ↦ h0.2 (subset_closure h0_succ2)
  have hqI_open : IsOpen (quad c '' I_open) := by
    refine isOpen_image_of_open_holomorphic hI_open (f' := fun z ↦ 2 * z) ?_ ?_
    · intro z _
      have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
        simpa [pow_one] using hasDerivAt_pow 2 z
      change HasDerivAt (fun w : ℂ ↦ w ^ 2 + c) (2 * z) z
      exact h1.add_const c
    · intro z hz
      exact mul_ne_zero (by norm_num) (fun hz0 ↦ hI0 (hz0 ▸ hz))
  have himg_eq : (quad c)^[r1] '' I_open = (quad c)^[r1 - 1] '' (quad c '' I_open) := by
    rw [← Set.image_comp]
    have hcomp : (quad c)^[r1 - 1] ∘ quad c = (quad c)^[r1] := by
      have hr' : r1 = (r1 - 1) + 1 := by omega
      conv_rhs => rw [hr', Function.iterate_succ]
    rw [hcomp]
  have hg'_ne : ∀ w ∈ quad c '' I_open, (∏ j ∈ Finset.range (r1 - 1), (2 * (quad c)^[j] w)) ≠ 0 := by
    rintro w ⟨z, hzI, rfl⟩
    have heq : deriv ((quad c)^[r1 - 1]) (quad c z) =
        ∏ j ∈ Finset.range (r1 - 1), (2 * (quad c)^[j] (quad c z)) :=
      (hasDerivAt_iter_quad c (r1 - 1) (quad c z)).deriv
    rw [← heq]
    refine deriv_iter_quad_ne_zero_of_orbit_ne_zero fun j hj ↦ ?_
    have hiter : (quad c)^[j] (quad c z) = (quad c)^[j + 1] z := (Function.iterate_succ_apply _ _ _).symm
    rw [hiter]
    exact zero_not_mem_iter_yoccozPrincipalSubpiece hcut hrec_succ (by omega) (by omega) hzI.1
  have hI_sym : ∀ z ∈ I_open, -z ∈ I_open := by
    intro z ⟨hzU, hzY⟩
    refine ⟨neg_mem_yoccozPiece_zero h hang hsq (by omega) hzU, fun hnegY ↦ hzY ?_⟩
    have hd2_pos : 1 ≤ yoccozPrincipalDepth c angles R d₀ (k + 2) := by
      have hstep : yoccozPrincipalDepth c angles R d₀ (k + 2) =
          yoccozPrincipalDepth c angles R d₀ (k + 1) + r1 := rfl
      omega
    have hneg_cl : Neg.neg '' closure (yoccozPrincipalPiece c angles R d₀ (k + 2)) ⊆
        closure (yoccozPrincipalPiece c angles R d₀ (k + 2)) := by
      have h1 : Neg.neg '' closure (yoccozPrincipalPiece c angles R d₀ (k + 2)) ⊆
          closure (Neg.neg '' yoccozPrincipalPiece c angles R d₀ (k + 2)) :=
        image_closure_subset_closure_image continuous_neg
      refine h1.trans (closure_mono ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact neg_mem_yoccozPiece_zero h hang hsq hd2_pos hy
    have := hneg_cl ⟨-z, hnegY, rfl⟩
    simpa using this
  refine two_mul_outer_add_image_inner_le_two_mul_succ_of_open_inj h hang hcut h0_succ2 hrec_succ
    hΓ_out hinj (fun γ'' hγ'' ↦ ⟨fun t _ ↦ (hΓ'' γ'' hγ'').2.1 t, fun t _ ↦ (hΓ'' γ'' hγ'').2.2.1 t⟩) ?_
  intro γ'' hγ''
  obtain ⟨hper, hmem, hdiff, hcont_d, hodd⟩ := hΓ'' γ'' hγ''
  let ginv := Function.invFunOn ((quad c)^[r1 - 1]) (quad c '' I_open)
  let γ' : ℝ → ℂ := ginv ∘ γ''
  have hγ'_per : ∀ t : ℝ, γ' (t + 1) = γ' t := fun t ↦ by simp [γ', hper t]
  have hγ'_mem : ∀ t : ℝ, γ' t ∈ quad c '' I_open := fun t ↦ by
    have hm : γ'' t ∈ (quad c)^[r1 - 1] '' (quad c '' I_open) := himg_eq ▸ hmem t
    exact Function.invFunOn_mem hm
  have hginv_deriv : ∀ y ∈ (quad c)^[r1 - 1] '' (quad c '' I_open),
      HasDerivAt ginv (∏ j ∈ Finset.range (r1 - 1), (2 * (quad c)^[j] (ginv y)))⁻¹ y :=
    fun y hy ↦ hasDerivAt_invFunOn_of_open_holomorphic_inj hqI_open
      (fun w _ ↦ hasDerivAt_iter_quad c (r1 - 1) w) hinj hg'_ne hy
  have hγ'_hasDeriv : ∀ t : ℝ,
      HasDerivAt γ' ((∏ j ∈ Finset.range (r1 - 1), (2 * (quad c)^[j] (γ' t)))⁻¹ * deriv γ'' t) t := by
    intro t
    have hm : γ'' t ∈ (quad c)^[r1 - 1] '' (quad c '' I_open) := himg_eq ▸ hmem t
    exact (hginv_deriv (γ'' t) hm).comp t (hdiff t)
  have hγ'_deriv_eq : ∀ t : ℝ,
      deriv γ' t = (∏ j ∈ Finset.range (r1 - 1), (2 * (quad c)^[j] (γ' t)))⁻¹ * deriv γ'' t :=
    fun t ↦ (hγ'_hasDeriv t).deriv
  have hγ'_cont : Continuous γ' :=
    continuous_iff_continuousAt.mpr fun t ↦ (hγ'_hasDeriv t).continuousAt
  have hγ'_dcont : Continuous (deriv γ') := by
    have heq : deriv γ' =
        fun t ↦ (∏ j ∈ Finset.range (r1 - 1), (2 * (quad c)^[j] (γ' t)))⁻¹ * deriv γ'' t :=
      funext hγ'_deriv_eq
    rw [heq]
    refine Continuous.mul ?_ hcont_d
    refine Continuous.inv₀ ?_ (fun t ↦ hg'_ne (γ' t) (hγ'_mem t))
    exact (continuous_iter_quad_deriv c (r1 - 1)).comp hγ'_cont
  have hK_conn : IsConnected (yoccozPrincipalPiece c angles R d₀ (k + 2)) :=
    ⟨⟨0, h0_succ2⟩, isPreconnected_connectedComponentIn⟩
  have hKA : Disjoint (yoccozPrincipalPiece c angles R d₀ (k + 2)) I_open :=
    Set.disjoint_left.mpr fun z hz hI ↦ hI.2 (subset_closure hz)
  exact exists_antipodal_double_lift_quad hI0 hI_sym hK_conn h0_succ2 hKA
    hγ'_per hγ'_mem (fun t ↦ (hγ'_deriv_eq t).symm ▸ hγ'_hasDeriv t) hγ'_dcont hodd

/-- Non-vacuity witness for `Odd (loopWind _ c)`: the circle `circleCurve c s` of radius `s > 0`
around `c` is `1`-periodic, `C¹`, and has `loopWind (circleCurve c s) c = 1` (hence odd). -/
public theorem loopWind_circleCurve (c : ℂ) {s : ℝ} (hs : 0 < s) :
    loopWind (circleCurve c s) c = 1 := by
  have hcont : ContinuousOn (circleCurve c s) (Icc (0 : ℝ) 1) := by
    unfold circleCurve
    have h1 : Continuous (fun t : ℝ ↦ ((2 * π * t - π : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).sub continuous_const)).mul
        continuous_const
    exact (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp h1))).continuousOn
  have hclosed : circleCurve c s 0 = circleCurve c s 1 := by
    unfold circleCurve
    congr 2
    have hdiff : ((2 * π * (1 : ℝ) - π : ℝ) : ℂ) * Complex.I =
        ((2 * π * (0 : ℝ) - π : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, circleCurve c s t ≠ c := by
    intro t _ heq
    have hzero : (s : ℂ) * Complex.exp (((2 * π * t - π : ℝ) : ℂ) * Complex.I) = 0 := by
      unfold circleCurve at heq
      linear_combination heq
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    exact Complex.exp_ne_zero _ ((mul_eq_zero.mp hzero).resolve_left hs0)
  let L : ℝ → ℂ := fun t ↦ Complex.log (s : ℂ) + ((2 * π * t - π : ℝ) : ℂ) * Complex.I
  have hL_cont : ContinuousOn L (Icc (0 : ℝ) 1) :=
    (continuous_const.add ((Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).mul continuous_const)).continuousOn
  have hL_exp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = circleCurve c s t - c := by
    intro t _
    simp only [L, circleCurve, Complex.exp_add,
      Complex.exp_log (Complex.ofReal_ne_zero.mpr hs.ne'), add_sub_cancel_left]
  refine loopWind_eq_of_lift hcont hclosed hne hL_cont hL_exp ?_
  simp only [L, Int.cast_one, one_mul]
  push_cast
  ring

/-- Concrete positive modulus lower bound on the outer subannulus `Y_{k+1} \ U_k` from a
diameter bound on `U_k` and an inner ball inside `Y_{k+1}`. -/
public theorem pos_curveModulus_yoccozOuterSubannulus_of_diam_le
    {c : ℂ} {angles : Finset ℂ} {R : ℝ} {d₀ k : ℕ} {r R_out : ℝ}
    (hr : 0 < r) (hR : r < R_out)
    (h0U : (0 : ℂ) ∈ yoccozPrincipalSubpiece c angles R d₀ k)
    (hdiam : Metric.diam (yoccozPrincipalSubpiece c angles R d₀ k) ≤ r)
    (hball : ball (0 : ℂ) R_out ⊆ yoccozPrincipalPiece c angles R d₀ (k + 1)) :
    0 < ENNReal.ofReal (stdModulus r R_out) ∧
    ENNReal.ofReal (stdModulus r R_out) ≤
      curveModulus
        (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
        (enclosingCurves
          (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
          (yoccozPrincipalSubpiece c angles R d₀ k)) := by
  have hU_sub : yoccozPrincipalSubpiece c angles R d₀ k ⊆ closedBall (0 : ℂ) r := by
    intro z hz
    rw [mem_closedBall]
    exact (Metric.dist_le_diam_of_mem (isBounded_yoccozPiece c angles R _ 0) hz h0U).trans hdiam
  have hstd_pos : 0 < stdModulus r R_out := div_pos (roundModulus_pos hr hR) (by positivity)
  refine ⟨ENNReal.ofReal_pos.mpr hstd_pos, ?_⟩
  exact stdModulus_le_curveModulus_enclosing hr hR hU_sub hball

end
end MandelbrotArea.Periods.Parapuzzle
