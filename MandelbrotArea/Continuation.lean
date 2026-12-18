module

public import MandelbrotArea.Stability
public import MandelbrotArea.Residual
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Propagating small returns through the interior

Uniform smallness on a small disk and boundedness on a larger disk imply
pointwise decay in the open larger disk. Apply the maximum modulus
principle on an annulus after dividing by an arbitrary power.
-/

open Set Filter Metric Function MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

private lemma annulus {h : ℂ → ℂ} (hd : Differentiable ℂ h) {a w : ℂ}
    {r R : ℝ} (hr : 0 < r) (hw : r < dist w a) (hR : dist w a < R)
    (j : ℕ) (outer : ∀ z ∈ closedBall a R, ‖h z‖ ≤ 4)
    (inner : ∀ z ∈ closedBall a r, ‖h z‖ ≤ 4 / R^j * r^j) :
    ‖h w‖ ≤ 4 * (dist w a / R)^j := by
  let U := ball a R ∩ (closedBall a r)ᶜ
  let g : ℂ → ℂ := fun z ↦ h z / (z-a)^j
  have pos : 0 < R := (hr.trans hw).trans hR
  have gd : DiffContOnCl ℂ g U := by
    apply DifferentiableOn.diffContOnCl
    have out : closure U ⊆ (ball a r)ᶜ :=
      isOpen_ball.isClosed_compl.closure_subset_iff.mpr fun _ hx h ↦ hx.2 (ball_subset_closedBall h)
    intro z hz
    have ne : z ≠ a := by
      rintro rfl
      exact out hz (mem_ball_self hr)
    exact ((hd z).div (((differentiableAt_id.sub_const a).pow j))
      (pow_ne_zero _ (sub_ne_zero.mpr ne))).differentiableWithinAt
  have bd (z) (hz : z ∈ frontier U) : ‖g z‖ ≤ 4 / R^j := by
    unfold g
    rw [norm_div, norm_pow, ← dist_eq_norm]
    rcases frontier_inter_subset _ _ hz with h | h
    · have he := mem_sphere.mp (frontier_ball_subset_sphere h.1)
      rw [he]
      exact div_le_div_of_nonneg_right (outer z (mem_closedBall.mpr he.le)) (by positivity)
    · have he := h.2
      rw [frontier_compl] at he
      have e := mem_sphere.mp (frontier_closedBall_subset_sphere he)
      rw [e, div_le_iff₀ (by positivity : 0 < r^j)]
      exact inner z (mem_closedBall.mpr e.le)
  have hu : w ∈ U := ⟨mem_ball.mpr hR, fun h ↦ hw.not_ge (mem_closedBall.mp h)⟩
  have b := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset inter_subset_left) gd bd (subset_closure hu)
  unfold g at b
  rw [norm_div, norm_pow, ← dist_eq_norm, div_le_iff₀ (pow_pos (hr.trans hw) _)] at b
  rw [div_pow, ← mul_div_assoc, ← div_mul_eq_mul_div]
  exact b

/-- A quantitative form of analytic continuation sufficient for
sequences of critical returns. -/
public lemma propagate {f : ℕ → ℂ → ℂ} (entire : ∀ n, Differentiable ℂ (f n))
    {a w : ℂ} {r R B k : ℝ} (hr : 0 < r) (hk : 0 < k) (hk1 : k < 1)
    (small : ∀ n, ∀ c ∈ closedBall a r, ‖f n c‖ ≤ B * k^n)
    (large : ∀ n, ∀ c ∈ closedBall a R, ‖f n c‖ ≤ 4) (hw : dist w a < R) :
    Tendsto (fun n ↦ ‖f n w‖) atTop (𝓝 0) := by
  have dec := (tendsto_pow_atTop_nhds_zero_of_lt_one hk.le hk1).const_mul B
  rw [mul_zero] at dec
  rcases le_or_gt (dist w a) r with h | h
  · exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ small n w (mem_closedBall.mpr h)) dec
  have hR := (hr.trans h).trans hw
  have d := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg dist_nonneg hR.le) ((div_lt_one hR).mpr hw)).const_mul (4:ℝ)
  rw [mul_zero] at d
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := (d.eventually_lt_const hε).exists
  filter_upwards [dec.eventually_lt_const (by positivity : 0 < 4 / R^j * r^j)] with n hn
  rw [dist_zero_right, norm_norm]
  exact (annulus (entire n) hr h hw j (large n)
    (fun z hz ↦ (small n z hz).trans hn.le)).trans_lt hj

/-- Nearby attraction propagates asymptotic periodicity to a bounded
parameter disk. -/
public theorem jump_tendsto {a c : ℂ} {q : ℕ} {R : ℝ} (ha : a ∈ test q)
    (sub : closedBall a R ⊆ M) (hc : dist c a < R) :
    ∃ m, Tendsto (fun n ↦ ‖jump m q n c‖) atTop (𝓝 0) := by
  obtain ⟨m,r,B,k,hr,_,hk,hk1,small⟩ := decay_near ha
  refine ⟨m, propagate (fun n ↦ (critical_entire _).sub (critical_entire _))
    hr hk hk1 small ?_ hc⟩
  intro n w hw
  apply (norm_sub_le _ _).trans
  exact (add_le_add (critical_bound (sub hw) _) (critical_bound (sub hw) _)).trans (by norm_num)

/-- If all periodic points are repelling, sufficiently small nonzero
returns must increase in size on the next step. The threshold can be
chosen simultaneously over the entire closed disk of radius two. -/
public lemma return_growth {c : ℂ} (h : Repelling c) {q : ℕ} (hq : 0 < q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ ≤ 2 → dist ((quad c)^[q] z) z < δ →
      dist ((quad c)^[q] z) z ≤ dist ((quad c)^[q] ((quad c)^[q] z)) ((quad c)^[q] z) := by
  let f := (quad c)^[q]
  have cont : Continuous f := (continuous_iff_continuousAt.mpr
    (fun x ↦ (quad_deriv c x).continuousAt) : Continuous (quad c)).iterate q
  let K := closedBall (0 : ℂ) 2 ∩ {z | ‖secant c (f z) z q‖ ≤ 1}
  have co : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le ((continuous_secant q).comp
      (continuous_const.prodMk (cont.prodMk continuous_id))).norm continuous_const)
  have out : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, δ ≤ dist (f z) z := by
    rcases eq_empty_or_nonempty K with e | ne
    · exact ⟨1, zero_lt_one, by simp [e]⟩
    obtain ⟨z,hz,mi⟩ := co.exists_isMinOn ne (cont.dist continuous_id).continuousOn
    refine ⟨_, dist_pos.mpr ?_, fun _ hx ↦ mi hx⟩
    intro e
    have b : ‖secant c (f z) z q‖ ≤ 1 := hz.2
    rw [e, id_eq, secant_diag] at b
    exact (h q hq z ((state c z q).1.trans e)).not_ge b
  obtain ⟨δ,hδ,lower⟩ := out
  refine ⟨δ,hδ,fun z hz small ↦ ?_⟩
  have hx : 1 < ‖secant c (f z) z q‖ := by
    by_contra! bad
    exact small.not_ge (lower z ⟨by simpa using hz, bad⟩)
  rw [distance_eq c ((quad c)^[q] z) z]
  exact le_mul_of_one_le_left dist_nonneg hx.le

public theorem jump_impossible {c : ℂ} (hc : c ∈ M) (h : Repelling c)
    (hi : Injective (fun n ↦ critical n c)) {q : ℕ} (hq : 0 < q) (m : ℕ) :
    ¬ Tendsto (fun n ↦ ‖jump m q n c‖) atTop (𝓝 0) := by
  intro lim
  obtain ⟨δ,hd,growth⟩ := return_growth h hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp (lim.eventually_lt_const hd)
  have pos : 0 < ‖jump m q N c‖ := by
    apply norm_pos_iff.mpr
    intro e
    have := hi (sub_eq_zero.mp e)
    rw [Nat.mul_succ] at this
    omega
  have lb (n : ℕ) (hn : N ≤ n) : ‖jump m q N c‖ ≤ ‖jump m q n c‖ := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      apply ih.trans
      have small := hN n hn
      simp only [jump, ← dist_eq_norm] at small ⊢
      rw [advance q m n] at small
      have up := growth _ (critical_bound hc (q*n+m)) small
      rw [← advance, ← advance] at up
      exact up
  obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop N).and (lim.eventually_lt_const pos)).exists
  exact hs.not_ge (lb n hn)

/-- An interior parameter in the residual set cannot be approximated by
attracting parameters, even when the proposed periods are unbounded. -/
public theorem interior_separation {c : ℂ} (hc : c ∈ residual) (hin : c ∈ interior M) :
    c ∉ closure (⋃ q, test q) := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hin)
  intro h
  obtain ⟨a,ha,near⟩ := Metric.mem_closure_iff.mp h (r/2) (half_pos hr)
  obtain ⟨q,hq⟩ := mem_iUnion.mp ha
  have inner : closedBall a (r/2) ⊆ M := by
    intro w hw
    apply sub
    rw [mem_closedBall]
    linarith [mem_closedBall.mp hw, dist_triangle w a c, dist_comm a c]
  obtain ⟨m,lim⟩ := jump_tendsto hq inner near
  obtain ⟨_,attr⟩ := mem_test.mp hq
  exact jump_impossible hc.1 hc.2.1 hc.2.2.1 attr.pos m lim

end
end MandelbrotArea.Periods
