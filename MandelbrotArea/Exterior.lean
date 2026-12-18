module

public import MandelbrotArea.ExteriorCost
import Ray.Analytic.Log
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# An elementary vanishing criterion for an invariant quadratic differential

Pull a univalent disk in the escaping set back along both square roots.
The area series pays for the square of the derivative of each inverse.
This avoids integrating the differential at any of its poles.
-/

open Set Metric Function MeasureTheory Filter
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def Esc (c z : ℂ) := ∃ n : ℕ, 3 ≤ ‖(quad c)^[n] z‖

variable {c : ℂ}

public lemma not_critical_esc (hc : c ∈ M) : ¬ Esc c c := by
  rintro ⟨n,h⟩
  rw [← critical_eq] at h
  linarith [critical_bound hc n]

public lemma Esc.back {z : ℂ} (h : Esc c (quad c z)) : Esc c z := by
  obtain ⟨n,h⟩ := h
  exact ⟨n+1,by rwa [iterate_succ_apply]⟩

private lemma step_large (hc : c ∈ M) {z : ℂ} (h : 3 ≤ ‖z‖) : 4 < ‖quad c z‖ := by
  have p : ‖c‖ ≤ 2 := critical_bound hc 0
  have t := norm_sub_norm_le (z^2) (-c)
  rw [norm_pow,norm_neg,sub_neg_eq_add] at t
  unfold quad
  nlinarith

private lemma pull_small (hc : c ∈ M) {z : ℂ} (n : ℕ) (h : ‖(quad c)^[n] z‖ ≤ 4) :
    ‖z‖ ≤ 4 := by
  induction n generalizing z with
  | zero => exact h
  | succ n ih =>
    rw [iterate_succ_apply] at h
    exact le_of_not_gt fun l ↦ (ih h).not_gt (step_large hc (by linarith))

@[expose] public def pulls (c : ℂ) (g : ℂ → ℂ) (k : ℕ) :=
  (quad c)^[k] ⁻¹' (g '' ball 0 1)

public lemma pulls_meas {g : ℂ → ℂ} (an : AnalyticOnNhd ℂ g (ball 0 1))
    (inj : InjOn g (ball 0 1)) (k : ℕ) : MeasurableSet (pulls c g k) :=
  (measurableSet_ball.image_of_continuousOn_injOn an.continuousOn inj).preimage
    (((show Continuous (quad c) from continuous_iff_continuousAt.mpr
      fun z ↦ (quad_deriv c z).continuousAt).iterate k).measurable)

public lemma pulls_sub (hc : c ∈ M) {g : ℂ → ℂ} (k : ℕ)
    (sm : ∀ z ∈ ball (0:ℂ) 1, ‖g z‖ ≤ 4) : pulls c g k ⊆ closedBall (0:ℂ) 4 := by
  rintro x ⟨z,hz,e⟩
  rw [mem_closedBall_zero_iff]
  exact pull_small hc k (by rw [← e]; exact sm z hz)

/-- The local estimate has to be paid only on final inverse disks. -/
@[expose] public def Pays (c : ℂ) (Q : ℂ → ℂ) (V : Set ℂ → ℝ) (E : Set ℂ) :=
  ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 1) → InjOn g (ball 0 1) →
    (∀ z ∈ ball (0:ℂ) 1, ‖g z‖ ≤ 4) → (∀ z ∈ ball (0:ℂ) 1, Esc c (g z)) →
    g '' ball 0 1 ⊆ E → π * ‖deriv g 0‖^2 * ‖Q (g 0)‖ ≤ V (g '' ball 0 1)

public lemma paid_pullback_le (hc : c ∈ M) {Q : ℂ → ℂ} {V : Set ℂ → ℝ}
    {E : Set ℂ} (p : Charge V) (bd : Pays c Q V E)
    (inv : ∀ x, Esc c x → ‖(2*x)^2 * Q (quad c x)‖ ≤ ‖Q x‖ + ‖Q (-x)‖)
    (k : ℕ) {g : ℂ → ℂ} (an : AnalyticOnNhd ℂ g (ball 0 1))
    (inj : InjOn g (ball 0 1)) (sm : ∀ z ∈ ball (0:ℂ) 1, ‖g z‖ ≤ 4)
    (es : ∀ z ∈ ball (0:ℂ) 1, Esc c (g z))
    (fine : pulls c g k ⊆ E) :
    π * ‖deriv g 0‖^2 * ‖Q (g 0)‖ ≤ V (pulls c g k) := by
  have zero : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  induction k generalizing g with
  | zero => exact bd g an inj sm es fine
  | succ k ih =>
    have a : AnalyticOnNhd ℂ (fun z ↦ g z - c) (ball 0 1) :=
      fun z hz ↦ (an z hz).sub analyticAt_const
    have nz (z) (hz : z ∈ ball (0:ℂ) 1) : g z - c ≠ 0 :=
      sub_ne_zero.mpr fun e ↦ not_critical_esc hc (e ▸ es z hz)
    obtain ⟨h,ha,_,he⟩ := a.exists_root nz (n := 2) (by decide)
    have fg (z) (hz : z ∈ ball (0:ℂ) 1) : quad c (h z) = g z := by
      rw [quad,← he z hz,sub_add_cancel]
    have hi : InjOn h (ball 0 1) := fun x hx y hy e ↦
      inj hx hy ((fg x hx).symm.trans ((congrArg (quad c) e).trans (fg y hy)))
    have hs (z) (hz : z ∈ ball (0:ℂ) 1) : ‖h z‖ ≤ 4 :=
      pull_small hc 1 (by simpa only [iterate_one,fg z hz] using sm z hz)
    have hx (z) (hz : z ∈ ball (0:ℂ) 1) : Esc c (h z) :=
      Esc.back (by rw [fg z hz]; exact es z hz)
    have na : AnalyticOnNhd ℂ (-h) (ball 0 1) := fun z hz ↦ (ha z hz).neg
    have ni : InjOn (-h) (ball 0 1) := fun _ hx _ hy e ↦ hi hx hy (neg_injective e)
    have ns (z) (hz : z ∈ ball (0:ℂ) 1) : ‖(-h) z‖ ≤ 4 := by simpa using hs z hz
    have neg (x) : quad c (-x) = quad c x := by simp [quad]
    have nx (z) (hz : z ∈ ball (0:ℂ) 1) : Esc c ((-h) z) :=
      Esc.back (by rw [Pi.neg_apply,neg,fg z hz]; exact es z hz)
    have dis : Disjoint (pulls c h k) (pulls c (-h) k) := by
      apply disjoint_left.mpr
      rintro x ⟨y,hy,ey⟩ ⟨z,hz,ez⟩
      have e : h y = -h z := ey.trans ez.symm
      have yz := inj hy hz (by rw [← fg y hy,← fg z hz,e,neg])
      subst z
      have t : h y = 0 := by linear_combination e/2
      apply nz y hy
      rw [he y hy,t]
      norm_num
    have sub : pulls c h k ∪ pulls c (-h) k ⊆ pulls c g (k+1) := by
      rintro x (⟨z,hz,ez⟩|⟨z,hz,ez⟩)
      · exact ⟨z,hz,by rw [iterate_succ_apply',← ez,fg z hz]⟩
      · exact ⟨z,hz,by rw [iterate_succ_apply',← ez, Pi.neg_apply,neg,fg z hz]⟩
    have bm := pulls_sub hc (k+1) sm
    have m := p.mono sub bm
    rw [p.add dis (pulls_meas na ni k) (sub.trans bm)] at m
    apply le_trans _ m
    apply le_trans _ (add_le_add (ih ha hi hs hx (subset_union_left.trans (sub.trans fine)))
      (ih na ni ns nx (subset_union_right.trans (sub.trans fine))))
    have de := ((quad_deriv c (h 0)).comp 0 (ha _ zero).differentiableAt.hasDerivAt)
    have dg : deriv g 0 = 2*h 0 * deriv h 0 :=
      (de.congr_of_eventuallyEq (show g =ᶠ[𝓝 0] quad c ∘ h from
        (mem_of_superset (ball_mem_nhds _ zero_lt_one) fun z hz ↦ (fg z hz).symm))).deriv
    have t := inv (h 0) (hx _ zero)
    rw [fg _ zero] at t
    have le := t
    rw [norm_mul,norm_pow] at le
    rw [dg,norm_mul,mul_pow,deriv.neg,norm_neg,Pi.neg_apply,← mul_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ π * ‖deriv h 0‖^2))
    exact le_of_eq (by ring)

public lemma paid_pullback (hc : c ∈ M) {Q : ℂ → ℂ} {V : Set ℂ → ℝ}
    {E : Set ℂ} (p : Charge V) (bd : Pays c Q V E)
    (inv : ∀ x, Esc c x → Q x + Q (-x) = (2*x)^2 * Q (quad c x))
    (k : ℕ) {g : ℂ → ℂ} (an : AnalyticOnNhd ℂ g (ball 0 1))
    (inj : InjOn g (ball 0 1)) (sm : ∀ z ∈ ball (0:ℂ) 1, ‖g z‖ ≤ 4)
    (es : ∀ z ∈ ball (0:ℂ) 1, Esc c (g z))
    (fine : pulls c g k ⊆ E) :
    π * ‖deriv g 0‖^2 * ‖Q (g 0)‖ ≤ V (pulls c g k) := by
  apply paid_pullback_le hc p bd _ k an inj sm es fine
  intro x a
  rw [← inv _ a]
  exact norm_add_le _ _

private lemma branch_estimate (hc : c ∈ M) {Q : ℂ → ℂ} {K : ℝ} (p : 0 ≤ K)
    (bd : ∀ z, Esc c z → ‖z‖ ≤ 4 → ‖Q z‖ ≤ K)
    (inv : ∀ x, Esc c x → Q x + Q (-x) = (2*x)^2 * Q (quad c x))
    (k : ℕ) {g : ℂ → ℂ} (an : AnalyticOnNhd ℂ g (ball 0 1))
    (inj : InjOn g (ball 0 1)) (sm : ∀ z ∈ ball (0:ℂ) 1, ‖g z‖ ≤ 4)
    (es : ∀ z ∈ ball (0:ℂ) 1, Esc c (g z)) :
    π * ‖deriv g 0‖^2 * ‖Q (g 0)‖ ≤ K * volume.real (pulls c g k) := by
  have zero : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  apply paid_pullback hc (Charge.ordinary.scale p) (E:=univ) _ inv k an inj sm es (subset_univ _)
  intro g an inj sm es _
  have fin := measure_ne_top_of_subset (μ := volume) (pulls_sub hc 0 sm) measure_closedBall_lt_top.ne
  have area := hasSum_volume_image_ball_one an inj fin
  have t := area.summable.le_tsum 1 (fun _ _ ↦ by positivity)
  rw [area.tsum_eq] at t
  have le : π * ‖deriv g 0‖^2 ≤ volume.real (pulls c g 0) := by
    simpa [iteratedDeriv_one,pulls] using t
  dsimp only
  rw [mul_comm K]
  exact mul_le_mul le (bd _ (es 0 zero) (sm 0 zero)) (norm_nonneg _) measureReal_nonneg

public lemma exterior_disk (hc : c ∈ M) {w : ℂ} (lo : 3 < ‖w‖) (hi : ‖w‖ < 4) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 1) ∧ InjOn g (ball 0 1) ∧
      (∀ t ∈ ball (0:ℂ) 1, 3 ≤ ‖g t‖ ∧ ‖g t‖ ≤ 4) ∧ Pairwise (Disjoint on pulls c g) ∧
      g 0 = w ∧ deriv g 0 ≠ 0 := by
  let d := min (‖w‖ - 3) (4 - ‖w‖)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  let g := fun t : ℂ ↦ w + d*t
  have gn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have an : AnalyticOnNhd ℂ g (ball 0 1) :=
    fun _ _ ↦ analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have inj : InjOn g (ball 0 1) := fun _ _ _ _ h ↦ mul_left_cancel₀ gn (add_left_cancel h)
  have both (t) (ht : t ∈ ball (0:ℂ) 1) : 3 ≤ ‖g t‖ ∧ ‖g t‖ ≤ 4 := by
    have b : ‖g t-w‖ < d := by
      unfold g
      rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le]
      exact mul_lt_of_lt_one_right hd (mem_ball_zero_iff.mp ht)
    have l := norm_sub_norm_le w (g t)
    rw [norm_sub_rev] at l
    have e : d ≤ ‖w‖-3 := min_le_left _ _
    have e' : d ≤ 4-‖w‖ := min_le_right _ _
    constructor <;> linarith [norm_sub_norm_le (g t) w]
  have sm := fun t ht ↦ (both t ht).2
  have dis : Pairwise (Disjoint on pulls c g) := by
    suffices ∀ i j, i < j → Disjoint (pulls c g i) (pulls c g j) from
      fun i j e ↦ (lt_or_gt_of_ne e).elim (this i j) (fun h ↦ (this j i h).symm)
    intro i j lt
    apply disjoint_left.mpr
    rintro x ⟨y,hy,ey⟩ ⟨z,hz,ez⟩
    have h : 4 < ‖(quad c)^[j] x‖ := by
      clear ez
      induction j,lt using Nat.le_induction with
      | base => rw [iterate_succ_apply',← ey]; exact step_large hc (both y hy).1
      | succ k _ ih => rw [iterate_succ_apply']; exact step_large hc (by linarith)
    rw [← ez] at h
    exact (sm z hz).not_gt h
  have dg : deriv g 0 = (d:ℂ) := by
    simp [g]
  exact ⟨g,an,inj,both,dis,by simp [g],dg ▸ gn⟩

/-- The transfer identity and boundedness on a bounded part of the
escaping set force vanishing on an open annulus. -/
public theorem exterior_zero (hc : c ∈ M) {Q : ℂ → ℂ} {K : ℝ} (p : 0 ≤ K)
    (bd : ∀ z, Esc c z → ‖z‖ ≤ 4 → ‖Q z‖ ≤ K)
    (inv : ∀ x, Esc c x → Q x + Q (-x) = (2*x)^2 * Q (quad c x))
    {w : ℂ} (lo : 3 < ‖w‖) (hi : ‖w‖ < 4) : Q w = 0 := by
  obtain ⟨g,an,inj,both,dis,gw,dg⟩ := exterior_disk hc lo hi
  have sm := fun t ht ↦ (both t ht).2
  have fin : ∑' k, volume (pulls c g k) ≠ ⊤ := by
    rw [← measure_iUnion dis (pulls_meas an inj)]
    exact measure_ne_top_of_subset (iUnion_subset fun k ↦ pulls_sub hc k sm)
      measure_closedBall_lt_top.ne
  have t := (ENNReal.summable_toReal fin).tendsto_atTop_zero.const_mul K
  rw [mul_zero] at t
  have le : π * ‖deriv g 0‖^2 * ‖Q (g 0)‖ ≤ 0 :=
    ge_of_tendsto t (Eventually.of_forall fun k ↦ branch_estimate hc p bd inv k an inj sm
      (fun z hz ↦ ⟨0,(both z hz).1⟩))
  rw [gw] at le
  by_contra ne
  exact (show 0 < π * ‖deriv g 0‖^2 * ‖Q w‖ by positivity).not_ge le

end
end MandelbrotArea.Periods
