module

public import MandelbrotArea.Enlargement
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Escape shells give quantitative disks at almost all bounded parameters

At a first failure of a disk estimate the parameter polynomial reaches
norm three. Schwarz's lemma puts a smaller ball in a shell which no
other iterate can visit. Vitali's lemma controls all those balls at once.
-/

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def shell (n : ℕ) : Set ℂ :=
  {w | ‖w‖ ≤ 5/2 ∧ ‖critical n w‖ ∈ Icc (5/2:ℝ) (7/2)}

public lemma shell_measurable (n : ℕ) : MeasurableSet (shell n) :=
  (isClosed_le continuous_norm continuous_const).measurableSet.inter
    ((critical_entire n).continuous.norm.measurable measurableSet_Icc)

private lemma beyond {w : ℂ} (hw : ‖w‖ ≤ 5/2) {n : ℕ} (h : 5/2 ≤ ‖critical n w‖) :
    7/2 < ‖critical (n+1) w‖ := by
  have le := norm_sub_norm_le (critical n w ^ 2) (-w)
  rw [sub_neg_eq_add, norm_neg, norm_pow] at le
  rw [critical]
  nlinarith

public lemma shell_disjoint : Pairwise (Function.onFun Disjoint shell) := by
  suffices step : ∀ n m, n < m → Disjoint (shell n) (shell m) from
    fun i j e ↦ (lt_or_gt_of_ne e).elim (step i j) (fun h ↦ (step j i h).symm)
  intro n m h
  refine disjoint_left.mpr fun w hw hm ↦ ?_
  apply hm.2.2.not_gt
  clear hm
  induction m,h using Nat.le_induction with
  | base => exact beyond hw.1 hw.2.1
  | succ m _ ih => exact beyond hw.1 (by linarith)

public theorem shell_summable : ∑' n, volume (shell n) ≠ ∞ := by
  rw [← measure_iUnion shell_disjoint shell_measurable]
  have sub : (⋃ n, shell n) ⊆ closedBall (0:ℂ) (5/2) := by
    refine iUnion_subset fun _ _ h ↦ ?_
    rw [mem_closedBall, dist_zero_right]
    exact h.1
  exact measure_ne_top_of_subset sub measure_closedBall_lt_top.ne

private lemma param_small {c w : ℂ} (hc : c ∈ M) (hw : dist w c ≤ 1/4) :
    ‖w‖ ≤ 5/2 := by
  have h : ‖c‖ ≤ 2 := critical_bound hc 0
  rw [dist_eq_norm] at hw
  linarith [norm_sub_norm_le w c]

private lemma ball_in_shell {c y : ℂ} (hc : c ∈ M) {n : ℕ} {R s : ℝ}
    (hR : R ≤ 1/4) (hs : 0 < s)
    (prev : ∀ z ∈ closedBall c R, ‖critical n z‖ ≤ 3)
    (hy : dist y c ≤ R-s) (hit : ‖critical (n+1) y‖ = 3) :
    ball y (s/96) ⊆ shell (n+1) := by
  have inR (z) (hz : z ∈ ball y s) : dist z c ≤ R := by
    linarith [mem_ball.mp hz, dist_triangle z y c]
  have large (z) (hz : z ∈ ball y s) : ‖critical (n+1) z‖ ≤ 12 := by
    rw [critical]
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    nlinarith [prev z (mem_closedBall.mpr (inR z hz)), norm_nonneg (critical n z),
      param_small hc ((inR z hz).trans hR)]
  have maps : MapsTo (critical (n+1)) (ball y s) (closedBall (critical (n+1) y) 24) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [large z hz])
  intro z hz
  have hz' := ball_subset_ball (show s/96 ≤ s by linarith) hz
  have step := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (critical_entire (n+1)).differentiableOn maps hz'
  have h : 24/s * dist z y ≤ 1/2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    linarith [mem_ball.mp hz]
  have a := (norm_sub_norm_le (critical (n+1) z) (critical (n+1) y))
  have b := (norm_sub_norm_le (critical (n+1) y) (critical (n+1) z))
  rw [norm_sub_rev] at b
  rw [dist_eq_norm] at step
  exact ⟨param_small hc ((inR z hz').trans hR), by constructor <;> linarith⟩

/-- Avoiding enlarged disks gives a valid step in the shrinking radii. -/
public theorem disk_step {c : ℂ} (hc : c ∈ M) {n k : ℕ} (hk : 0 < k)
    (away : c ∉ enlarge (shell (n+1)) (scale k)) {R : ℝ} (hR : 0 < R) (h1 : R ≤ 1/4)
    (prev : ∀ z ∈ closedBall c R, ‖critical n z‖ ≤ 3) :
    ∀ z ∈ closedBall c (R*(1-(1/2:ℝ)^k)), ‖critical (n+1) z‖ ≤ 3 := by
  intro z hz
  by_contra! hi
  let s := R * (1/2:ℝ)^k
  have hs : 0 < s := by unfold s; positivity
  have hsk : s < R := mul_lt_of_lt_one_right hR (pow_lt_one₀
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk.ne')
  rw [mul_sub, mul_one] at hz
  have hit : (3:ℝ) ∈ Icc ‖critical (n+1) c‖ ‖critical (n+1) z‖ :=
    ⟨(critical_bound hc _).trans (by norm_num),hi.le⟩
  obtain ⟨y,hy,e⟩ := (convex_closedBall c (R-s)).isPreconnected.intermediate_value
    (mem_closedBall_self (sub_nonneg.mpr hsk.le)) hz
    (critical_entire (n+1)).continuous.norm.continuousOn hit
  have sub := ball_in_shell hc h1 hs prev (mem_closedBall.mp hy) e
  have eq : scale k * (s/96) = 256*R/96 := by
    unfold scale s
    rw [div_pow, one_pow]
    field_simp
  apply away
  refine mem_enlarge (by positivity) (by linarith) sub ?_
  rw [dist_comm, eq]
  linarith [mem_closedBall.mp hy]

/-- The product is the fraction of the initial radius still available
after the first n steps. -/
@[expose] public def radius (δ : ℝ) (d : ℕ → ℝ) (n : ℕ) :=
  δ * ∏ i ∈ Finset.range n, (1-d i)

/-- Cube-summable relative losses in parameter disks. -/
@[expose] public def Controlled (c : ℂ) : Prop :=
  ∃ (δ : ℝ) (d : ℕ → ℝ), 0 < δ ∧ (∀ i, d i ∈ Icc (0:ℝ) (1/2)) ∧
    Summable (fun i ↦ (d i)^3) ∧
    ∀ n, ∀ w ∈ closedBall c (radius δ d n), ‖critical n w‖ ≤ 3

public lemma radius_bounds {δ : ℝ} (hδ : 0 < δ) {d : ℕ → ℝ}
    (hd : ∀ i, d i ∈ Icc (0:ℝ) (1/2)) (n : ℕ) :
    0 < radius δ d n ∧ radius δ d n ≤ δ := by
  unfold radius
  exact ⟨mul_pos hδ (Finset.prod_pos fun i _ ↦ by linarith [(hd i).2]),
    mul_le_of_le_one_right hδ.le (Finset.prod_le_one₀ (fun i _ ↦ by linarith [(hd i).2])
      (fun i _ ↦ sub_le_self _ (hd i).1))⟩

public theorem controlled_ae :
    ∀ᵐ c : ℂ ∂volume, c ∈ M → Controlled c := by
  filter_upwards [avoid_disks shell_summable] with c hj hc
  obtain ⟨j,summ,good⟩ := hj
  obtain ⟨N,hN⟩ := eventually_atTop.mp good
  let d (i : ℕ) := (1/2:ℝ) ^ (max 1 (j (i+1)))
  have hd (i : ℕ) : d i ∈ Icc (0:ℝ) (1/2) := by
    refine ⟨by unfold d; positivity,?_⟩
    simpa [d] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (le_max_left 1 (j (i+1)))
  have sm : Summable (fun i ↦ d i ^ 3) := by
    apply ((summable_nat_add_iff 1).mpr summ).of_nonneg_of_le
      (fun _ ↦ pow_nonneg (hd _).1 _)
    intro i
    exact pow_le_pow_left₀ (hd i).1 (pow_le_pow_of_le_one
      (by norm_num) (by norm_num) (le_max_right _ _)) _
  have early : ∀ᶠ w in 𝓝 c, ∀ i ∈ Iic N, ‖critical i w‖ < 3 := by
    rw [eventually_all_finite (finite_Iic N)]
    intro i _
    exact (critical_entire i).continuous.norm.continuousAt.eventually
      (gt_mem_nhds ((critical_bound hc i).trans_lt (by norm_num)))
  obtain ⟨r,hr,near⟩ := nhds_basis_closedBall.eventually_iff.mp early
  let δ := min r (1/4)
  have hδ : 0 < δ := lt_min hr (by norm_num)
  refine ⟨δ,d,hδ,hd,sm,?_⟩
  have bound (n : ℕ) (hn : n ≤ N) : ∀ w ∈ closedBall c (radius δ d n), ‖critical n w‖ ≤ 3 :=
    fun _ hw ↦ (near (closedBall_subset_closedBall
      ((radius_bounds hδ hd n).2.trans (min_le_left _ _)) hw) n hn).le
  intro n
  induction n with
  | zero => exact bound 0 (Nat.zero_le _)
  | succ n ih =>
    rcases le_total (n+1) N with h | h
    · exact bound _ h
    obtain ⟨pos,avoid⟩ := hN (n+1) h
    have eq : radius δ d (n+1) = radius δ d n * (1-(1/2:ℝ)^j (n+1)) := by
      rw [radius, Finset.prod_range_succ, ← mul_assoc]
      simp only [radius, d, max_eq_right (show 1 ≤ j (n+1) from pos)]
    rw [eq]
    exact disk_step hc pos avoid (radius_bounds hδ hd n).1
      ((radius_bounds hδ hd n).2.trans (min_le_right _ _)) ih

end
end MandelbrotArea.Periods
