import SJStatement
/- Radial reduction for the Mandelbrot area swarm.
   Adapted from https://github.com/omerliran/mandelbrot-area-lean/tree/ba84900a24dc91ee57af119a9e9bd8b424192805
   Attracting, Cycles, AllPeriods, Extension, Atoms, Radial, Spectrum and Moments.
   The primitive of the logarithmic derivative supplies each analytic square root.
   Escape and boundedness are proved directly from the shared orbit definition. -/
namespace MandelbrotArea
open Metric Function Filter Set MeasureTheory
open scoped Topology

/-- On a disk a nonvanishing analytic function has a square root.
Integrate f'/f with a prescribed logarithm at the center. -/
private lemma analytic_square_root {p : ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (ball p r))
    (hn : ∀ z ∈ ball p r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball p r) ∧ ∀ z ∈ ball p r, f z = g z ^ 2 := by
  have d : DifferentiableOn ℂ (fun z ↦ deriv f z / f z) (ball p r) :=
    hf.deriv.differentiableOn.div hf.differentiableOn hn
  obtain ⟨F,Fp,D⟩ := d.isExactOn_ball.with_val_at p (Complex.log (f p))
  have ap : p ∈ ball p r := mem_ball_self hr
  have aF : AnalyticOnNhd ℂ F (ball p r) :=
    (show DifferentiableOn ℂ F (ball p r) from
      fun z hz ↦ (D z hz).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  let u := fun z ↦ f z / Complex.exp (F z)
  have du (z : ℂ) (hz : z ∈ ball p r) : HasDerivAt u 0 z := by
    have d₀ := (hf z hz).differentiableAt.hasDerivAt.div (D z hz).cexp (Complex.exp_ne_zero _)
    convert d₀ using 1
    field_simp [hn z hz]
    ring
  have cu {x y : ℂ} (hx : x ∈ ball p r) (hy : y ∈ ball p r) := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball p r).isPreconnected
    (show DifferentiableOn ℂ u (ball p r) from
      fun z hz ↦ (du z hz).differentiableAt.differentiableWithinAt)
    (fun {z} hz ↦ (du z hz).deriv) hx hy
  refine ⟨fun z ↦ Complex.exp (F z / 2),fun z hz ↦ ((aF z hz).div_const (c := 2)).cexp,?_⟩
  intro z hz
  have e := cu hz ap
  simp only [u,Fp,Complex.exp_log (hn p ap),div_self (hn p ap)] at e
  rw [sq, ← Complex.exp_add, add_halves]
  exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp e

variable {c p : ℂ} {r : ℝ}

private lemma inverse_branch (hr : 0 < r)
    (avoid : ∀ n : ℕ, (quad c)^[n] c ∉ ball p r)
    (m : ℕ) (a : ℂ) (ha : (quad c)^[m] a = p) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball p r) ∧ g p = a ∧
      ∀ z ∈ ball p r, (quad c)^[m] (g z) = z := by
  induction m generalizing a with
  | zero => exact ⟨id, analyticOnNhd_id, ha.symm, fun _ _ ↦ rfl⟩
  | succ m ih =>
    rw [iterate_succ_apply] at ha
    obtain ⟨h, hol, hp, he⟩ := ih _ ha
    have ana : AnalyticOnNhd ℂ (fun z ↦ h z - c) (ball p r) :=
      fun z hz ↦ (hol z hz).sub analyticAt_const
    have nz : ∀ z ∈ ball p r, h z - c ≠ 0 := by
      intro z hz e
      have eq := he z hz
      rw [sub_eq_zero.mp e] at eq
      exact avoid m (eq.symm ▸ hz)
    obtain ⟨g, ga, hg⟩ := analytic_square_root hr ana nz
    have fg (z : ℂ) (hz : z ∈ ball p r) : quad c (g z) = h z := by
      rw [quad, ← hg z hz, sub_add_cancel]
    have sq : g p ^ 2 = a ^ 2 := add_right_cancel ((fg p (mem_ball_self hr)).trans hp)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e | e
    · refine ⟨g, ga, e, fun z hz ↦ ?_⟩
      rw [iterate_succ_apply, fg z hz, he z hz]
    · refine ⟨fun z ↦ -g z, fun z hz ↦ (ga z hz).neg, by simp [e], fun z hz ↦ ?_⟩
      rw [iterate_succ_apply, show quad c (-g z) = quad c (g z) by simp [quad],
        fg z hz, he z hz]

private lemma preimage_bound {R : ℝ} (hc : ‖c‖ ≤ R) (h2 : 2 ≤ R)
    (n : ℕ) (z : ℂ) (hz : ‖(quad c)^[n] z‖ ≤ R) : ‖z‖ ≤ R := by
  induction n generalizing z with
  | zero => exact hz
  | succ n ih =>
    rw [iterate_succ_apply] at hz
    have le := (norm_sub_le (quad c z) c).trans (add_le_add (ih _ hz) hc)
    rw [quad, add_sub_cancel_right, norm_pow] at le
    by_contra! h
    nlinarith

/-- Every disk centered at an attracting periodic point meets the orbit
of the critical value. The period need not be minimal. -/
theorem critical_approach {q : ℕ} {μ : ℂ}
    (hp : (quad c)^[q] p = p) (hd : HasDerivAt ((quad c)^[q]) μ p)
    (hμ : ‖μ‖ < 1) (hr : 0 < r) :
    ∃ n : ℕ, (quad c)^[n] c ∈ ball p r := by
  by_contra! avoid
  let R := max (max 2 ‖c‖) (r + ‖p‖)
  have h2 : 2 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc : ‖c‖ ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR : r + ‖p‖ ≤ R := le_max_right _ _
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hμ).mul_const
    ((R + ‖p‖) / r)
  rw [zero_mul] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds zero_lt_one)).exists
  have fix : (quad c)^[q*n] p = p := by rw [iterate_mul, iterate_fixed hp]
  obtain ⟨g, ga, gp, ge⟩ := inverse_branch hr avoid (q*n) p fix
  have maps : MapsTo g (ball p r) (closedBall (g p) (R + ‖p‖)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm, gp]
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    apply preimage_bound hc h2 (q*n)
    rw [ge z hz]
    rw [mem_ball, dist_eq_norm] at hz
    linarith [norm_sub_norm_le z p]
  have bound := Complex.norm_deriv_le_div_of_mapsTo_ball ga.differentiableOn maps hr
  have d := hd.iterate p hp n
  rw [← iterate_mul] at d
  have dg := (ga _ (mem_ball_self hr)).differentiableAt.hasDerivAt
  have comp := d.comp_of_eq p dg gp.symm
  have eq : (quad c)^[q*n] ∘ g =ᶠ[𝓝 p] id := by
    filter_upwards [ball_mem_nhds p hr] with z hz using ge z hz
  have one := (comp.congr_of_eventuallyEq eq.symm).unique (hasDerivAt_id p)
  have h := congrArg norm one
  rw [norm_mul, norm_pow, norm_one] at h
  exact hn.not_ge (h ▸ mul_le_mul_of_nonneg_left bound (pow_nonneg (norm_nonneg μ) n))

theorem quad_deriv (c z : ℂ) : HasDerivAt (quad c) (2 * z) z := by
  unfold quad
  simpa using (hasDerivAt_pow 2 z).add_const c

structure Attracts (c p : ℂ) (q : ℕ) : Prop where
  pos : 0 < q
  fix : (quad c)^[q] p = p
  derivative : ∃ μ : ℂ, HasDerivAt ((quad c)^[q]) μ p ∧ ‖μ‖ < 1

namespace Attracts

variable {c p y : ℂ} {q m : ℕ}

private lemma cont (c : ℂ) (n : ℕ) : Continuous ((quad c)^[n]) :=
  (show Continuous (quad c) from continuous_iff_continuousAt.mpr
    fun z ↦ (quad_deriv c z).continuousAt).iterate n

/-- Returns arbitrarily late, even when the critical point is preperiodic. -/
private lemma late (h : Attracts c p q) {s : Set ℂ} (hs : s ∈ 𝓝 p) (N : ℕ) :
    ∃ n ≥ N, (quad c)^[n] c ∈ s := by
  have he : (quad c)^[q*N] p = p := by rw [iterate_mul, iterate_fixed h.fix]
  have hn : (quad c)^[q*N] ⁻¹' s ∈ 𝓝 p :=
    (cont c (q*N)).continuousAt.preimage_mem_nhds (by rwa [he])
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨μ, hd, hμ⟩ := h.derivative
  obtain ⟨n, en⟩ := critical_approach h.fix hd hμ hr
  refine ⟨q*N+n, (Nat.le_mul_of_pos_left N h.pos).trans (Nat.le_add_right _ _), ?_⟩
  rw [iterate_add_apply]
  exact sub en

lemma mem (h : Attracts c p q) : c ∈ M := by
  let R := max (max 2 ‖c‖) (1 + ‖p‖)
  have h2 : 2 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc : ‖c‖ ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hp : 1 + ‖p‖ ≤ R := le_max_right _ _
  refine ⟨R, ?_⟩
  rintro (_|n)
  · simp only [iterate_zero_apply,norm_zero]
    linarith
  obtain ⟨m,hm,t⟩ := h.late (ball_mem_nhds p zero_lt_one) n
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [iterate_succ_apply,show quad c 0 = c by simp [quad]]
  apply preimage_bound hc h2 k
  rw [← iterate_add_apply]
  rw [mem_ball,dist_eq_norm] at t
  linarith [norm_sub_norm_le ((quad c)^[k+n] c) p]

end Attracts

/-- A critical orbit outside radius two grows at least linearly. -/
lemma finite_M : volume M ≠ ⊤ := by
  apply measure_ne_top_of_subset _ (measure_closedBall_lt_top (x := (0:ℂ)) (r := 2)).ne
  rintro c ⟨R,hR⟩
  rw [mem_closedBall,dist_zero_right]
  by_contra! hc
  let δ := ‖c‖ * (‖c‖ - 2)
  have hd : 0 < δ := mul_pos (by linarith) (by linarith)
  have grow (n : ℕ) : ‖c‖ + n*δ ≤ ‖(quad c)^[n] c‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := norm_sub_le (quad c ((quad c)^[n] c)) c
      rw [quad,add_sub_cancel_right,norm_pow] at h
      have le : ‖c‖ ≤ ‖(quad c)^[n] c‖ :=
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)).trans ih
      rw [iterate_succ_apply',Nat.cast_succ,quad]
      unfold δ at *
      nlinarith only [ih,h,mul_nonneg (sub_nonneg.mpr le)
        (show 0 ≤ ‖(quad c)^[n] c‖ + ‖c‖ - 1 by linarith)]
  obtain ⟨n,hn⟩ := exists_nat_gt (R/δ)
  have lim := hR (n+1)
  rw [iterate_succ_apply,show quad c 0 = c by simp [quad]] at lim
  linarith [grow n, (div_lt_iff₀ hd).mp hn]

namespace Periods
open scoped Real Function
noncomputable section
lemma state (c z : ℂ) (n : ℕ) :
    (orbit c z n).1 = (quad c)^[n] z ∧
    HasDerivAt ((quad c)^[n]) (orbit c z n).2 z := by
  induction n with
  | zero => exact ⟨rfl, hasDerivAt_id _⟩
  | succ n ih =>
    simp only [orbit, ih.1, iterate_succ']
    exact ⟨rfl, (quad_deriv c _).comp z ih.2⟩

lemma continuous_orbit (n : ℕ) :
    Continuous (fun w : ℂ × ℂ ↦ orbit w.1 w.2 n) := by
  induction n with
  | zero => exact continuous_snd.prodMk continuous_const
  | succ n ih =>
    exact ((ih.fst.pow 2).add continuous_fst).prodMk
      ((continuous_const.mul ih.fst).mul ih.snd)

theorem mem_test {q : ℕ} {c : ℂ} : c ∈ test q ↔ ∃ z, Attracts c z q := by
  constructor
  · rintro ⟨z, e, h⟩
    have hq : 0 < q := by
      by_contra! hq
      simp [Nat.eq_zero_of_le_zero hq, orbit] at h
    exact ⟨z, hq, (state c z q).1.symm.trans e, _, (state c z q).2, h⟩
  · rintro ⟨z, hz⟩
    obtain ⟨μ, d, small⟩ := hz.derivative
    exact ⟨z, (state c z q).1.trans hz.fix, by rwa [(state c z q).2.unique d]⟩

/-- Project a countable union of closed sets. Sigma compactness ensures
that the projection is Borel. -/
lemma measurable_test (q : ℕ) : MeasurableSet (test q) := by
  let S (n : ℕ) := {w : ℂ × ℂ | (orbit w.1 w.2 q).1 = w.2} ∩
    {w : ℂ × ℂ | ‖(orbit w.1 w.2 q).2‖ ≤ 1 - 1 / ((n : ℝ)+1)}
  have closed (n : ℕ) : IsClosed (S n) :=
    (isClosed_eq (continuous_orbit q).fst continuous_snd).inter
      (isClosed_le (continuous_orbit q).snd.norm continuous_const)
  have eq : test q = Prod.fst '' (⋃ n, S n) := by
    ext c
    constructor
    · rintro ⟨z, hz, hv⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hv)
      refine ⟨(c,z), mem_iUnion.mpr ⟨n, hz, ?_⟩, rfl⟩
      exact le_sub_comm.mpr hn.le
    · rintro ⟨⟨c,z⟩, hw, rfl⟩
      obtain ⟨n, hz, hv⟩ := mem_iUnion.mp hw
      exact ⟨z, hz, lt_of_le_of_lt hv (sub_lt_self _ (by positivity))⟩
  have sig : IsSigmaCompact (⋃ n, S n) := isSigmaCompact_iUnion S fun n ↦
    isSigmaCompact_univ.of_isClosed_subset (closed n) (subset_univ _)
  obtain ⟨K, hK, e⟩ := sig.image continuous_fst
  rw [eq, ← e]
  exact MeasurableSet.iUnion fun i ↦ (hK i).measurableSet

lemma mem_layer {q : ℕ} {c : ℂ} :
    c ∈ layer q ↔ c ∈ test q ∧ ∀ i < q, c ∉ test i := by
  simp [layer]

lemma layer_measurable (q : ℕ) : MeasurableSet (layer q) :=
  (measurable_test q).inter (MeasurableSet.iUnion fun i ↦
    MeasurableSet.iUnion fun _ ↦ measurable_test i).compl

lemma layer_disjoint : Pairwise (Disjoint on layer) := by
  intro i j ne
  refine Set.disjoint_left.mpr fun c hi hj ↦ ?_
  have a := mem_layer.mp hi
  have b := mem_layer.mp hj
  exact (lt_or_gt_of_ne ne).elim (fun l ↦ b.2 i l a.1) (fun l ↦ a.2 j l b.1)

lemma test_subset (q : ℕ) : test q ⊆ M := by
  intro c hc
  obtain ⟨z, hz⟩ := mem_test.mp hc
  exact hz.mem

theorem union_layer : (⋃ q, layer q) = ⋃ q, test q := by
  classical
  ext c
  constructor
  · intro h
    obtain ⟨q, hq⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨q, hq.1⟩
  · intro h
    have ex := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨Nat.find ex, mem_layer.mpr
      ⟨Nat.find_spec ex, fun _ hlt ↦ Nat.find_min ex hlt⟩⟩

lemma all_subset : (⋃ q, test q) ⊆ M := iUnion_subset test_subset

theorem period_sum :
    HasSum (fun q ↦ volume.real (layer q)) (volume.real M - volume.real exceptional) := by
  have fin : volume (⋃ q, test q) ≠ ⊤ := measure_ne_top_of_subset all_subset finite_M
  have h := measure_iUnion (μ := volume) layer_disjoint layer_measurable
  rw [union_layer] at h
  have hq (q : ℕ) : volume (layer q) ≠ ⊤ :=
    measure_ne_top_of_subset (sdiff_subset.trans (test_subset q)) finite_M
  have total : (∑' q, volume (layer q)) ≠ ⊤ := h ▸ fin
  have e : volume.real M - volume.real exceptional = ∑' q, volume.real (layer q) := by
    rw [exceptional, attracting, measureReal_sdiff all_subset (MeasurableSet.iUnion measurable_test)
      finite_M, sub_sub_cancel, measureReal_def, h, ENNReal.tsum_toReal_eq hq]
    rfl
  rw [e]
  exact (ENNReal.summable_toReal total).hasSum

private lemma no_zero (c : ℂ) : c ∉ test 0 := by
  rintro ⟨z, _, small⟩
  simp [orbit] at small

theorem layer_zero : layer 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun c hc ↦ no_zero c hc.1

lemma area_sum : Summable area := period_sum.summable

lemma area_nonneg (q : ℕ) : 0 ≤ area q := measureReal_nonneg

lemma denom_bound {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) (q : ℕ) :
    1-r ≤ ‖1+z^q‖ := by
  have le := (norm_nonneg _).trans hz
  by_cases h : q = 0
  · rw [h,pow_zero,one_add_one_eq_two,Complex.norm_ofNat]
    linarith
  have t := norm_sub_norm_le (1:ℂ) (-(z^q))
  rw [norm_one,norm_neg,norm_pow,sub_neg_eq_add] at t
  have e := pow_le_pow_of_le_one (norm_nonneg z) (hz.trans hr.le)
    (show 1 ≤ q from Nat.pos_of_ne_zero h)
  rw [pow_one] at e
  linarith

lemma piece_bound {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) (q : ℕ) :
    ‖piece q z‖ ≤ area q * (2/(1-r)) := by
  rw [piece,norm_mul,Complex.norm_real,Real.norm_of_nonneg (area_nonneg q),norm_div,
    norm_mul,Complex.norm_ofNat,norm_pow]
  apply mul_le_mul_of_nonneg_left _ (area_nonneg q)
  exact div_le_div₀ (by norm_num)
    (by linarith [pow_le_one₀ (norm_nonneg z) (hz.trans hr.le) (n := q)])
    (sub_pos.mpr hr) (denom_bound hz hr q)

lemma scaled_bound {z : ℂ} {r : ℝ} (hz : ‖z‖ = 1) (hr : 0 ≤ r) (h1 : r < 1)
    (q : ℕ) : ‖((1-r:ℝ):ℂ) * piece q (r*z)‖ ≤ 2*area q := by
  have e : ‖(r:ℂ)*z‖ = r := by rw [norm_mul,Complex.norm_real, Real.norm_of_nonneg hr,hz,mul_one]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr h1.le)]
  refine (mul_le_mul_of_nonneg_left (piece_bound e.le h1 q) (sub_nonneg.mpr h1.le)).trans_eq ?_
  have p := sub_pos.mpr h1
  field_simp

end
end Periods
end MandelbrotArea
/-!
# Distribution of the area among roots of minus one

The period-q area is shared equally among the q complex roots of
z^q = -1. Repeated roots from different periods add their masses.
-/

open Filter Set Metric MeasureTheory Polynomial
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

def share (q : ℕ) (w : ℂ) : ℝ :=
  if w^q = -1 then area q / q else 0

def atom (w : ℂ) : ℝ := ∑' q, share q w

lemma share_nonneg (q : ℕ) (w : ℂ) : 0 ≤ share q w := by
  unfold share
  split
  · exact div_nonneg (area_nonneg q) (by positivity)
  · exact le_rfl

lemma order_pos {w : ℂ} {q : ℕ} (h : w^q = -1) : 0 < q := by
  by_contra! e
  norm_num [Nat.eq_zero_of_le_zero e] at h

lemma shares_summable (w : ℂ) : Summable (fun q ↦ share q w) := by
  refine area_sum.of_nonneg_of_le (fun q ↦ share_nonneg _ _) ?_
  intro q
  unfold share
  split
  · rename_i h
    exact div_le_self (area_nonneg q) (by exact_mod_cast order_pos h)
  · exact area_nonneg _

private lemma card_roots {q : ℕ} (hq : 0 < q) : (nthRootsFinset q (-1:ℂ)).card = q := by
  have sep := separable_X_pow_sub_C (-1:ℂ) (n := q) (by exact_mod_cast hq.ne') (by norm_num)
  change ((X^q - C (-1:ℂ)).roots.toFinset).card = q
  rw [Multiset.toFinset_card_of_nodup (nodup_roots sep),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_X_pow_sub_C]

private lemma share_support (q : ℕ) (w : ℂ) (hw : w ∉ nthRootsFinset q (-1:ℂ)) :
    share q w = 0 := by
  have ne : w^q ≠ -1 := fun h ↦ hw ((mem_nthRootsFinset (order_pos h) _).mpr h)
  simp [share,ne]

lemma share_total (q : ℕ) : ∑' w, share q w = area q := by
  rcases q.eq_zero_or_pos with e | h
  · simp [e, share, area, layer_zero]
  rw [tsum_eq_sum (share_support q)]
  have e : ∀ w ∈ nthRootsFinset q (-1:ℂ), share q w = area q / q :=
    fun w hw ↦ by simp [share,(mem_nthRootsFinset h _).mp hw]
  rw [Finset.sum_congr rfl e,Finset.sum_const,card_roots h,nsmul_eq_mul]
  field_simp

lemma share_summable : Summable (Function.uncurry share) := by
  apply (summable_prod_of_nonneg (fun z ↦ share_nonneg z.1 z.2)).mpr
  refine ⟨fun q ↦ summable_of_ne_finset_zero (s := nthRootsFinset q (-1:ℂ))
    (share_support q),?_⟩
  simp only [share_total]
  exact area_sum

/-- The sum of the radial masses is exactly the attracting area. -/
theorem atom_total : ∑' w : ℂ, atom w = ∑' q, volume.real (layer q) := by
  unfold atom
  rw [share_summable.tsum_comm]
  simp only [share_total,area]

end
end MandelbrotArea.Periods
/-!
# Radial limits on the unit circle

At a direction w with w^q = -1 for at least one period, the scaled
radial limit is strictly negative. All resonant periods contribute
with the same sign.
-/

open Filter Set Metric MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

lemma radial_one (q : ℕ) (w : ℂ) :
    Tendsto (fun r : ℝ ↦ ((1-r:ℝ):ℂ) * piece q (r*w)) (𝓝[<] 1)
      (𝓝 (-2 * (share q w : ℂ))) := by
  have l : Tendsto (fun r : ℝ ↦ (r:ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  by_cases e : w^q = -1
  · have nq : (q:ℂ) ≠ 0 := by exact_mod_cast (order_pos e).ne'
    have g := tendsto_finsetSum (Finset.range q) (fun i _ ↦ l.pow i)
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at g
    have h := (((l.pow q).const_mul ((-2:ℂ) * area q)).div g nq)
    rw [one_pow,mul_one] at h
    rw [share,ite_eq_left e,Complex.ofReal_div,Complex.ofReal_natCast,← mul_div_assoc]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have ne : (1:ℂ) - r ≠ 0 := sub_ne_zero.mpr (by
      exact_mod_cast (show (1:ℝ) ≠ r from (show r < 1 from hr).ne'))
    simp only [Pi.div_apply]
    rw [piece,mul_pow,e,Complex.ofReal_sub,Complex.ofReal_one,mul_neg_one,← sub_eq_add_neg,
      ← mul_neg_geom_sum, div_mul_eq_div_div]
    field_simp
  · have ne : 1 + w^q ≠ 0 := by
      intro h
      exact e (eq_neg_of_add_eq_zero_right h)
    have p := (l.mul_const w).pow q
    rw [one_mul] at p
    have h := ((tendsto_const_nhds (x := (1:ℂ))).sub l).mul
      ((((p.const_mul 2).div (p.const_add 1) ne)).const_mul (area q:ℂ))
    simpa only [piece,share,ite_eq_right e,Complex.ofReal_sub,Complex.ofReal_one,sub_self,
      zero_mul,Complex.ofReal_zero,mul_zero,Pi.div_apply] using h

/-- Every radial weight can be recovered directly from B. -/
theorem radial_limit {w : ℂ} (hw : ‖w‖ = 1) :
    Tendsto (fun r : ℝ ↦ ((1-r:ℝ):ℂ) * B (r*w)) (𝓝[<] 1) (𝓝 (-2*(atom w : ℂ))) := by
  simp only [B,atom,Complex.ofReal_tsum,← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (area_sum.mul_left 2)
    (fun q ↦ radial_one q w) ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with r hr q
  exact scaled_bound hw hr.1.le hr.2 q

/-- A direction with nonzero radial weight is on the unit circle. -/
lemma atom_support : Function.support atom ⊆ {w : ℂ | ‖w‖ = 1} := by
  intro w hw
  by_contra ne
  have h (q : ℕ) : w^q ≠ -1 := by
    intro e
    have t := congrArg norm e
    rw [norm_pow,norm_neg,norm_one] at t
    exact ne ((pow_left_inj₀ (norm_nonneg w) zero_le_one (order_pos e).ne').mp
      (t.trans (one_pow _).symm))
  exact hw (by simp [atom,share,h])

lemma scaledRadial_eq {w : ℂ} (hw : ‖w‖ = 1) :
    scaledRadial w = -2 * (atom w : ℂ) := (radial_limit hw).limUnder_eq

theorem attracting_area :
    volume.real attracting = volume.real M - volume.real exceptional := by
  rw [exceptional, attracting, measureReal_sdiff all_subset (MeasurableSet.iUnion measurable_test)
    finite_M, sub_sub_cancel]

theorem radial_convergence : RadialConvergence := by
  constructor
  · intro z hz
    exact (Summable.of_norm_bounded (area_sum.mul_right (2/(1-‖z‖)))
      (fun q ↦ piece_bound le_rfl hz q)).hasSum
  · intro w hw
    simpa only [scaledRadial_eq hw] using radial_limit hw

theorem radial_sum : HasSum (fun w : {z : ℂ | ‖z‖ = 1} ↦ scaledRadial w.val)
    (-2 * (volume.real attracting : ℂ)) := by
  have h : HasSum atom (volume.real attracting) := by
    have s : Summable atom := share_summable.prod_symm.prod
    exact s.hasSum_iff.mpr (atom_total.trans (period_sum.tsum_eq.trans attracting_area.symm))
  have t := (hasSum_subtype_iff_of_support_subset atom_support).mpr h
  have u := (Complex.hasSum_ofReal.mpr t).mul_left (-2)
  simpa only [Function.comp_apply, fun w : {z : ℂ | ‖z‖ = 1} ↦ scaledRadial_eq w.property] using u

theorem radialReduction : SJGoal.stmt :=
  ⟨finite_M,radial_convergence,attracting_area,radial_sum⟩

end
end MandelbrotArea.Periods

theorem SJGoal.check : SJGoal.stmt := MandelbrotArea.Periods.radialReduction
