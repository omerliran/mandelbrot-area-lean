module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Vanishing weighted triangle defect

A strict triangle gap at any point of a disk, including its center,
persists on a closed subdisk away from zero. Uniform approximation
there forces a positive lower bound on the weighted mass.
-/

open Set Filter Metric MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods.Stationary

variable {ι : Type*} {L : Filter ι} {R : ℝ} {K : Set ℂ}
  {F G : ι → ℂ → ℂ} {H B : ℂ → ℂ}

private lemma close_on (h : TendstoLocallyUniformlyOn F H L (ball 0 R))
    (k : IsCompact K) (sub : K ⊆ ball 0 R) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in L, ∀ w ∈ K, dist (H w) (F i w) < ε :=
  tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact k).mp (h.mono sub)) ε e

/-- Move off the missing point before choosing the closed subdisk. -/
private lemma positive_disk {q : ℂ → ℝ} {w : ℂ}
    (cont : ContinuousOn q (ball 0 R)) (hw : w ∈ ball 0 R) (pos : 0 < q w) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ ball 0 R ∧ 0 ∉ K ∧ 0 < volume.real K ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, 5*ε < q z := by
  let ε := q w / 10
  have e : 0 < ε := by unfold ε; positivity
  have large : 5*ε < q w := by unfold ε; linarith only [pos]
  have near : ∀ᶠ z in 𝓝 w, z ∈ ball 0 R ∧ 5*ε < q z :=
    (isOpen_ball.eventually_mem hw).and
      ((cont.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.eventually_const_lt large)
  have off : ∀ᶠ z in 𝓝[≠] w, z ≠ 0 := by
    by_cases zero : w = 0
    · subst w
      exact self_mem_nhdsWithin
    exact eventually_ne_nhdsWithin zero
  obtain ⟨y,ny,hy,ly⟩ := (off.and (near.filter_mono nhdsWithin_le_nhds)).exists
  have around : ∀ᶠ z in 𝓝 y, z ∈ ball 0 R ∧ z ≠ 0 ∧ 5*ε < q z :=
    (isOpen_ball.eventually_mem hy).and ((eventually_ne_nhds ny).and
      ((cont.continuousAt (isOpen_ball.mem_nhds hy)).tendsto.eventually_const_lt ly))
  obtain ⟨r,rp,all⟩ := nhds_basis_closedBall.mem_iff.mp around
  have k := isCompact_closedBall y r
  exact ⟨closedBall y r, k, fun _ hz ↦ (all hz).1, fun h ↦ (all h).2.1 rfl,
    ENNReal.toReal_pos (measure_closedBall_pos volume y rp).ne' k.measure_lt_top.ne,
    ε, e, fun _ hz ↦ (all hz).2.2⟩

private lemma defect_lower {a b x y : ℂ} {ε : ℝ}
    (large : 5*ε < ‖b‖ + ‖a-b‖ - ‖a‖)
    (u : dist a x < ε) (v : dist b y < ε) :
    ε ≤ ‖y‖ + ‖x-y‖ - ‖x‖ := by
  have j := dist_triangle b y 0
  have k := dist_triangle4 a x y b
  have l := dist_triangle x a 0
  rw [dist_zero_right, dist_zero_right] at j l
  rw [dist_comm y b, dist_eq_norm a b, dist_eq_norm x y] at k
  rw [dist_comm x a] at l
  linarith only [large, u, v, j, k, l]

/-- Vanishing weighted defect on compact subsets of the punctured disk
forces equality in the triangle inequality throughout the disk. -/
public theorem defect_limit [L.NeBot] (p : 0 < R)
    (h : TendstoLocallyUniformlyOn F H L (ball 0 R))
    (b : TendstoLocallyUniformlyOn G B L (ball 0 R))
    (hf : ∀ᶠ i in L, ContinuousOn (F i) (ball 0 R))
    (hg : ∀ᶠ i in L, ContinuousOn (G i) (ball 0 R))
    (mass : ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 R → 0 ∉ K →
      Tendsto (fun i ↦ ∫ w in K, (‖G i w‖ + ‖F i w - G i w‖ - ‖F i w‖) / ‖w‖^2)
        L (𝓝 0)) :
    ∀ w ∈ ball 0 R, ‖B w‖ + ‖H w - B w‖ ≤ ‖H w‖ := by
  intro w hw
  by_contra! bad
  have hc := h.continuousOn hf.frequently
  have bc := b.continuousOn hg.frequently
  have cont : ContinuousOn (fun z ↦ ‖B z‖ + ‖H z - B z‖ - ‖H z‖) (ball 0 R) :=
    (bc.norm.add (hc.sub bc).norm).sub hc.norm
  obtain ⟨K,k,sub,away,area,ε,e,large⟩ := positive_disk cont hw (sub_pos.mpr bad)
  have nz (z : ℂ) (hz : z ∈ K) : 0 < ‖z‖ :=
    norm_pos_iff.mpr fun eq ↦ away (eq ▸ hz)
  apply (mul_pos area (div_pos e (pow_pos p 2))).not_ge
  apply ge_of_tendsto (mass K k sub away)
  filter_upwards [hf, hg, close_on h k sub e, close_on b k sub e] with i f g u v
  have reg : ContinuousOn
      (fun z ↦ (‖G i z‖ + ‖F i z - G i z‖ - ‖F i z‖) / ‖z‖^2) K :=
    (((g.norm.add (f.sub g).norm).sub f.norm).mono sub).div
      (continuous_norm.continuousOn.pow 2) (fun z hz ↦ (pow_pos (nz z hz) 2).ne')
  have ci : IntegrableOn (fun _ : ℂ ↦ ε / R^2) K := integrableOn_const k.measure_lt_top.ne
  rw [← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on ci (reg.integrableOn_compact k) k.measurableSet ?_
  intro z hz
  refine (div_le_div_of_nonneg_left e.le (pow_pos (nz z hz) 2)
    (pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp (sub hz)).le 2)).trans ?_
  exact div_le_div_of_nonneg_right (defect_lower (large z hz) (u z hz) (v z hz))
    (sq_nonneg _)

/-- Once the limits agree on a compact set off zero, the weighted
difference is uniformly small there. -/
public theorem weighted_close
    (h : TendstoLocallyUniformlyOn F H L (ball 0 R))
    (b : TendstoLocallyUniformlyOn G B L (ball 0 R))
    (k : IsCompact K) (sub : K ⊆ ball 0 R) (away : 0 ∉ K)
    (eq : EqOn H B K) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in L, ∀ w ∈ K, ‖F i w - G i w‖ / ‖w‖^2 ≤ ε := by
  obtain ⟨s,p,clear⟩ := Metric.mem_nhds_iff.mp
    (k.isClosed.isOpen_compl.mem_nhds (show (0 : ℂ) ∈ Kᶜ from away))
  have d : 0 < ε * s^2 / 2 := by positivity
  filter_upwards [close_on h k sub d, close_on b k sub d] with i u v w hw
  have lb : s ≤ ‖w‖ := le_of_not_gt fun t ↦ clear (mem_ball_zero_iff.mpr t) hw
  have l := (dist_comm _ _).trans_lt (u w hw)
  have r := v w hw
  rw [← eq hw] at r
  rw [div_le_iff₀ (pow_pos (p.trans_le lb) 2), ← dist_eq_norm]
  refine (dist_triangle _ (H w) _).trans ?_
  exact (show dist (F i w) (H w) + dist (H w) (G i w) ≤ ε * s^2 by
    linarith only [l,r]).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le lb 2) e.le)

end MandelbrotArea.Periods.Stationary
