module

public import KB.RateBase

/-!
# One defect density for all intermediate inverse branches

Pair the terminal differential with its maximizing phase. Pull this phase
back once for the whole time interval. The resulting nonnegative density
at time zero controls cancellation on any pair of branches over any
common parametrized target, even when the comparison time is chosen later.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function Metric MLC MLC.Quad
open scoped Topology Real Classical

namespace MandelbrotArea.Kurik.Rate

/-- The loss from adding two contributions to a quadratic differential. -/
def triangleLoss (a b : ℂ) : ℝ := ‖a‖ + ‖b‖ - ‖a + b‖

lemma triangleLoss_nonneg (a b : ℂ) : 0 ≤ triangleLoss a b :=
  sub_nonneg.mpr (norm_add_le a b)

/-- A phase seen through the differential with derivative 'd'. The
definition is total and assigns zero at a critical point. -/
private def twist (d : ℂ) : ℂ := (‖d‖ : ℂ) ^ 2 / d ^ 2

private lemma twist_bound (d : ℂ) : ‖twist d‖ ≤ 1 := by
  rw [twist, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _

private lemma twist_mul (d e : ℂ) : twist (d * e) = twist d * twist e := by
  simp only [twist, norm_mul, Complex.ofReal_mul, mul_pow, div_mul_div_comm]

private def back (c : ℂ) (σ : ℂ → ℂ) (z : ℂ) : ℂ := twist (2 * z) * σ (f c z)

private def peak (Q : ℂ → ℂ) (z : ℂ) : ℂ := (‖Q z‖ : ℂ) / Q z

private lemma peak_bound (Q : ℂ → ℂ) (z : ℂ) : ‖peak Q z‖ ≤ 1 := by
  rw [peak, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _

private lemma peak_eq (Q : ℂ → ℂ) (z : ℂ) : (Q z * peak Q z).re = ‖Q z‖ := by
  by_cases h : Q z = 0
  · simp [h]
  rw [peak, mul_div_cancel₀ _ h, Complex.ofReal_re]

private lemma back_bound (c : ℂ) {σ : ℂ → ℂ} (h : ∀ z, ‖σ z‖ ≤ 1) (z : ℂ) :
    ‖back c σ z‖ ≤ 1 := by
  rw [back, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (h _)).trans (twist_bound _)

private lemma backs_bound (c : ℂ) {σ : ℂ → ℂ} (h : ∀ z, ‖σ z‖ ≤ 1) (n : ℕ) :
    ∀ z, ‖(back c)^[n] σ z‖ ≤ 1 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iterate_succ_apply']
    exact back_bound c ih

private lemma backs_formula (c : ℂ) (σ : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    (back c)^[n] σ z = twist (deriv (f c)^[n] z) * σ ((f c)^[n] z) := by
  induction n generalizing z with
  | zero => simp [twist]
  | succ n ih =>
    have hd : deriv (f c)^[n.succ] z = deriv (f c)^[n] (f c z) * (2 * z) :=
      ((differentiable_iterate c n (f c z)).hasDerivAt.comp z (hasDerivAt_f c z)).deriv
    rw [iterate_succ_apply' (back c), back, ih, hd,
      twist_mul (deriv (f c)^[n] (f c z)), iterate_succ_apply]
    ring

private lemma measurable_back (c : ℂ) {σ : ℂ → ℂ} (h : Measurable σ) :
    Measurable (back c σ) := by
  have hf := (differentiable_f c).continuous.measurable
  unfold back twist
  fun_prop

private lemma measurable_backs (c : ℂ) {σ : ℂ → ℂ} (h : Measurable σ) (n : ℕ) :
    Measurable ((back c)^[n] σ) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iterate_succ_apply']
    exact measurable_back c ih

private lemma real_term (q d s : ℂ) :
    (q * (twist d * s)).re / ‖d‖ ^ 2 = (q / d ^ 2 * s).re := by
  by_cases h : d = 0
  · simp [h]
  have hn : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [← Complex.div_ofReal_re, Complex.ofReal_pow, twist]
  congr 1
  field_simp

private lemma push_back_eq (c : ℂ) (Q σ : ℂ → ℂ) :
    pushR c (fun z => (Q z * back c σ z).re) =
      fun z => (push c Q z * σ z).re := by
  funext z
  have he : f c (rt c z) = z := by rw [f_eq, rt_sq, sub_add_cancel]
  have he' : f c (-rt c z) = z := by rw [f_eq, neg_sq, rt_sq, sub_add_cancel]
  simp only [pushR, push, back, he, he', real_term, add_mul, Complex.add_re]

private lemma integrate_density (c : ℂ) {g : ℂ → ℝ} (hg : Integrable g) :
    Integrable (pushR c g) ∧ ∫ z, pushR c g z = ∫ z, g z := by
  simpa only [preimage_univ, integrableOn_univ, setIntegral_univ] using
    integral_pushR (c := c) (g := g) MeasurableSet.univ hg.integrableOn

lemma measurable_push (c : ℂ) {Q : ℂ → ℂ} (hQ : Measurable Q) :
    Measurable (push c Q) := by
  have ht : Measurable (rt c) := by unfold rt; fun_prop
  unfold push
  fun_prop

lemma push_norm_le (c : ℂ) (Q : ℂ → ℂ) (z : ℂ) :
    ‖push c Q z‖ ≤ pushR c (fun w => ‖Q w‖) z := by
  unfold push pushR
  exact (norm_add_le _ _).trans (by simp only [norm_div, norm_pow, le_refl])

lemma integrable_push (c : ℂ) {Q : ℂ → ℂ} (hQ : Measurable Q) (hi : Integrable Q) :
    Integrable (push c Q) := by
  exact (integrate_density c hi.norm).1.mono' (measurable_push c hQ).aestronglyMeasurable
    (Eventually.of_forall (push_norm_le c Q))

lemma mass_push_le (c : ℂ) {Q : ℂ → ℂ} (hQ : Measurable Q) (hi : Integrable Q) :
    mass (push c Q) ≤ mass Q := by
  obtain ⟨h, e⟩ := integrate_density c hi.norm
  exact (integral_mono (integrable_push c hQ hi).norm h (push_norm_le c Q)).trans_eq e

lemma iterate_push_data (c : ℂ) {Q : ℂ → ℂ} (hQ : Measurable Q) (hi : Integrable Q) (n : ℕ) :
    Measurable ((push c)^[n] Q) ∧ Integrable ((push c)^[n] Q) ∧
      mass ((push c)^[n] Q) ≤ mass Q := by
  induction n with
  | zero => exact ⟨hQ, hi, le_rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    exact ⟨measurable_push c ih.1, integrable_push c ih.1 ih.2.1,
      (mass_push_le c ih.1 ih.2.1).trans ih.2.2⟩

private lemma pair_le (a b : ℂ) (hb : ‖b‖ ≤ 1) : (a * b).re ≤ ‖a‖ := by
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hb

private lemma integrable_pair {Q σ : ℂ → ℂ} (hQ : Measurable Q) (hi : Integrable Q)
    (hm : Measurable σ) (hs : ∀ z, ‖σ z‖ ≤ 1) :
    Integrable (fun z => (Q z * σ z).re) := by
  refine hi.norm.mono' (Complex.measurable_re.comp (hQ.mul hm)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun z => ?_
  change ‖(Q z * σ z).re‖ ≤ ‖Q z‖
  rw [Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hs _)

private lemma integral_backs (c : ℂ) {Q σ : ℂ → ℂ} (hQ : Measurable Q) (hi : Integrable Q)
    (hm : Measurable σ) (hs : ∀ z, ‖σ z‖ ≤ 1) (n : ℕ) :
    ∫ z, (Q z * (back c)^[n] σ z).re = ∫ z, ((push c)^[n] Q z * σ z).re := by
  induction n generalizing Q with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply' (back c), iterate_succ_apply (push c)]
    have e := (integrate_density c (integrable_pair hQ hi
      (measurable_back c (measurable_backs c hm n)) (back_bound c (backs_bound c hs n)))).2
    rw [push_back_eq] at e
    exact e.symm.trans (ih (measurable_push c hQ) (integrable_push c hQ hi))

private lemma weighted_pair (q d e s : ℂ) :
    ‖q * e ^ 2‖ - (q * e ^ 2 * (twist (d * e) * s)).re =
      (‖q‖ - (q * (twist d * s)).re) * ‖e‖ ^ 2 := by
  have h : e ^ 2 * twist e = (‖e‖ : ℂ) ^ 2 := by
    by_cases he : e = 0
    · simp [he]
    exact mul_div_cancel₀ _ (pow_ne_zero 2 he)
  have hx : q * e ^ 2 * (twist (d * e) * s) =
      (‖e‖ : ℂ) ^ 2 * (q * (twist d * s)) := by
    rw [twist_mul, ← h]
    ring
  rw [hx, ← Complex.ofReal_pow, Complex.re_ofReal_mul, norm_mul, norm_pow]
  ring

private lemma loss_le_pair (a b r : ℂ) (hr : ‖r‖ ≤ 1) :
    triangleLoss a b ≤ (‖a‖ - (a * r).re) + (‖b‖ - (b * r).re) := by
  have h := pair_le (a + b) r hr
  rw [add_mul, Complex.add_re] at h
  unfold triangleLoss
  linarith only [h]

private lemma loss_le_backs (c : ℂ) (Q σ : ℂ → ℂ) (hs : ∀ z, ‖σ z‖ ≤ 1)
    {n t : ℕ} (ht : t ≤ n) {z w a b : ℂ}
    (he : (f c)^[t] z = (f c)^[t] w)
    (hd : deriv (f c)^[t] z * a = deriv (f c)^[t] w * b) :
    triangleLoss (Q z * a ^ 2) (Q w * b ^ 2) ≤
      (‖Q z‖ - (Q z * (back c)^[n] σ z).re) * ‖a‖ ^ 2 +
      (‖Q w‖ - (Q w * (back c)^[n] σ w).re) * ‖b‖ ^ 2 := by
  let τ := (back c)^[n - t] σ
  have htau : (back c)^[n] σ = (back c)^[t] τ := by
    unfold τ
    rw [← iterate_add_apply, Nat.add_sub_of_le ht]
  have h := loss_le_pair (Q z * a ^ 2) (Q w * b ^ 2)
    (twist (deriv (f c)^[t] z * a) * τ ((f c)^[t] z))
    (by
      rw [norm_mul]
      have ht' : ‖τ ((f c)^[t] z)‖ ≤ 1 := backs_bound c hs (n - t) _
      exact (mul_le_of_le_one_right (norm_nonneg _) ht').trans (twist_bound _))
  rw [weighted_pair, hd, he, weighted_pair] at h
  rw [htau, backs_formula, backs_formula, he]
  exact h

/-- A single time-zero density, with its mass identity and the simultaneous
comparison for every pair of inverse branches. Here 'a' and 'b' are the
derivatives of the two parametrizations at the point under comparison.
Only equality of the target values and target derivatives is required. -/
structure IsPushDefect (c : ℂ) (Q : ℂ → ℂ) (n : ℕ) (D : ℂ → ℝ) : Prop where
  measurable : Measurable D
  nonneg : ∀ z, 0 ≤ D z
  integrable : Integrable D
  integral : ∫ z, D z = mass Q - mass ((push c)^[n] Q)
  loss_le : ∀ {t : ℕ}, t ≤ n → ∀ {z w a b : ℂ},
    (f c)^[t] z = (f c)^[t] w →
    deriv (f c)^[t] z * a = deriv (f c)^[t] w * b →
    triangleLoss (Q z * a ^ 2) (Q w * b ^ 2) ≤ D z * ‖a‖ ^ 2 + D w * ‖b‖ ^ 2

/-- Pulling back one terminal phase controls losses at all earlier times. -/
theorem exists_push_defect (c : ℂ) {Q : ℂ → ℂ} (hQ : Measurable Q) (hi : Integrable Q)
    (n : ℕ) : ∃ D, IsPushDefect c Q n D := by
  let σ := peak ((push c)^[n] Q)
  have hs : ∀ z, ‖σ z‖ ≤ 1 := peak_bound _
  have hm : Measurable σ := by
    have h := (iterate_push_data c hQ hi n).1
    exact (Complex.measurable_ofReal.comp h.norm).div h
  have hb := backs_bound c hs n
  have hmb := measurable_backs c hm n
  have hpi := integrable_pair hQ hi hmb hb
  refine ⟨fun z => ‖Q z‖ - (Q z * (back c)^[n] σ z).re, ?_, ?_, ?_, ?_, ?_⟩
  · exact hQ.norm.sub (Complex.measurable_re.comp (hQ.mul hmb))
  · exact fun z => sub_nonneg.mpr (pair_le _ _ (hb z))
  · exact hi.norm.sub hpi
  · rw [integral_sub hi.norm hpi, integral_backs c hQ hi hm hs]
    simp only [σ, peak_eq, mass]
  · intro t ht z w a b he hd
    exact loss_le_backs c Q σ hs ht he hd

/-- Two differentiable charts over the same target germ. No choice of
coordinates on the target, and no disjointness assumption, enters this
pointwise bound. -/
theorem IsPushDefect.loss_le_branches {c : ℂ} {Q : ℂ → ℂ} {n t : ℕ} {D : ℂ → ℝ}
    (hD : IsPushDefect c Q n D) (ht : t ≤ n) {I J : ℂ → ℂ} {u : ℂ}
    (hI : DifferentiableAt ℂ I u) (hJ : DifferentiableAt ℂ J u)
    (he : ((f c)^[t] ∘ I) =ᶠ[𝓝 u] ((f c)^[t] ∘ J)) :
    triangleLoss (pull I Q u) (pull J Q u) ≤
      D (I u) * ‖deriv I u‖ ^ 2 + D (J u) * ‖deriv J u‖ ^ 2 := by
  refine hD.loss_le ht (z := I u) (w := J u) (a := deriv I u) (b := deriv J u)
    he.eq_of_nhds ?_
  exact ((differentiable_iterate c t (I u)).hasDerivAt.comp u hI.hasDerivAt).deriv.symm.trans
    (he.deriv_eq.trans ((differentiable_iterate c t (J u)).hasDerivAt.comp u hJ.hasDerivAt).deriv)

end MandelbrotArea.Kurik.Rate
