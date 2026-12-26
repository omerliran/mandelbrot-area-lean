module

public import KB.TrapJoin

/-! # A uniform trapping disk in the phase and parameter planes -/

@[expose] public section
noncomputable section
open Set Function Metric MLC Filter
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

theorem trap_sizes {W K t : ℝ} (hW : 0 < W) (ht : 1 < t) (B : ℕ) :
    ∃ r d : ℝ, 0 < r ∧ r ≤ W ∧ 0 < d ∧ d < t-1 ∧ d < 1 ∧
      K^B * (K^(B+1) * r^2 + 2/(t-1) * d) ≤ r/8 := by
  have h₁ : ∀ᶠ x : ℝ in 𝓝[>] 0, K^B * (K^(B+1)*x) < 1/8 := by
    have hc : Continuous (fun x : ℝ => K^B * (K^(B+1)*x)) := by fun_prop
    exact (hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (gt_mem_nhds (by norm_num : K^B * (K^(B+1)*0) < 1/8))
  have pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨r, hr, hrw, h⟩ := (pos.and
    (((gt_mem_nhds hW).filter_mono nhdsWithin_le_nhds).and h₁)).exists
  change 0 < r at hr
  have hh : K^B * (K^(B+1)*r^2 + 2/(t-1)*0) < r/8 := by
    linarith only [mul_lt_mul_of_pos_right h hr]
  have h₂ : ∀ᶠ x : ℝ in 𝓝[>] 0, K^B * (K^(B+1)*r^2 + 2/(t-1)*x) < r/8 := by
    have hc : Continuous (fun x : ℝ => K^B * (K^(B+1)*r^2 + 2/(t-1)*x)) := by fun_prop
    exact (hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (gt_mem_nhds hh)
  have ht' : ∀ᶠ x : ℝ in 𝓝[>] 0, x < t-1 :=
    (gt_mem_nhds (sub_pos.mpr ht)).filter_mono nhdsWithin_le_nhds
  have hone : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 :=
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨d, hd, hdt, hd1, hb⟩ := (pos.and (ht'.and (hone.and h₂))).exists
  exact ⟨r, d, hr, le_of_lt hrw, hd, hdt, hd1, hb.le⟩

namespace Phases.Cluster

variable {c : ℂ} {P : Phases c} {l B : ℕ} {t : ℝ} (W : P.Cluster l B t)

theorem trap (hl : P.GapDepth l) (ht : 1 < t) {r d : ℝ} (hr : r ≤ P.chartWidth l)
    (hd : 0 < d) (hd' : d < t-1)
    (hb : P.chartCost l^B * (P.chartCost l^(B+1)*r^2 + 2/(t-1)*d) ≤ r/8)
    {u : ℂ} (hu : u ∈ ball W.H.v (d * W.H.r)) :
    MapsTo (f u)^[W.H.k * P.p W.m + W.H.s] (closedBall 0 (r * P.rad W.a))
      (closedBall 0 (r * P.rad W.a / 8)) := by
  have hk := P.chartCost_one l
  have hk' := zero_lt_one.trans_le hk
  have he := sub_pos.mpr ht
  have hw := P.chartWidth_pos l
  let E := P.chartCost l^(B+1)*r^2 + 2/(t-1)*d
  have hp : 0 ≤ E := by unfold E; positivity
  have hs : P.chartCost l^B * E ≤ P.chartWidth l / 2 := hb.trans (by linarith)
  have hs' : P.chartCost l^(B+1)*r^2 ≤ P.chartWidth l/2 := by
    have hh : E ≤ P.chartWidth l / 2 := (le_mul_of_one_le_left hp (one_le_pow₀ hk)).trans hs
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2/(t-1)*d)).trans hh
  obtain ⟨hu', hj⟩ := W.join_bound ht hd' hu
  intro z hz
  rw [mem_closedBall, dist_zero_right] at hz ⊢
  have hf := W.forward hl hu' hr hs' hz
  have hjoin := (dist_triangle _ (x u W.H.s) _).trans (add_le_add hf hj)
  rw [← add_mul] at hjoin
  rw [iterate_add_apply]
  refine (W.backward hl hu' hp hs hjoin).trans ?_
  exact (mul_le_mul_of_nonneg_right hb (P.rad_pos W.a).le).trans_eq (by ring)

end Phases.Cluster
end MandelbrotArea.Kurik.Rate
