module

public import KB.RateWindow

/-!
# A last fold whose scale dominates the local defect
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases.Landing

variable {c : ℂ} {P : Phases c} (H : P.Landing)

structure Cut where
  K : Set ℂ
  r : ℝ
  φ : ℕ → ℕ
  n : ℕ → ℕ
  θ : ℕ → ℝ
  pos : 0 < r
  le : r ≤ H.r
  mono : StrictMono φ
  maps : ∀ i, MapsTo (H.W (φ i)) (ball 0 r) K
  time : ∀ i, H.t (φ i) + P.p (n i) + 1 ≤ H.horizon (φ i)
  power : ∀ i, P.rad (H.m (φ i)) * θ i = P.rad (n i)
  scale : ∀ i, 0 < θ i
  small : Tendsto θ atTop (𝓝 0)
  loss : Tendsto (fun i => (H.S.test (φ i)).error K / (θ i)^2) atTop (𝓝 0)

theorem select_cut : Nonempty H.Cut := by
  obtain ⟨K, r, hc, hd, hr, hr', hm⟩ := H.window
  have hA := zero_lt_one.trans_le P.one
  let d := fun i => i * P.h
  let w := fun i => 1 / P.A^d i
  have hw (i : ℕ) : 0 < w i := by unfold w; positivity
  have he : Tendsto (fun k => (H.S.test k).error K) atTop (𝓝 0) := H.S.lim.defect K hc hd
  have h (i : ℕ) : ∀ᶠ k in atTop,
      MapsTo (H.W k) (ball 0 r) K ∧ H.depth + d i + 3 ≤ H.S.d k ∧
      (H.S.test k).error K < (1/2:ℝ)^i * w i ^ 2 := by
    have hpos : 0 < (1/2:ℝ)^i * w i ^ 2 := by have := hw i; positivity
    exact hm.and ((H.S.growth.tendsto_atTop.eventually (eventually_ge_atTop _)).and
      (he.eventually (gt_mem_nhds hpos)))
  obtain ⟨φ, hp, hh⟩ := extraction_forall_of_eventually h
  let m := H.m ∘ φ
  let n := fun i => m i + d i
  let θ := fun i => P.rad (n i) / P.rad (m i)
  have hs (i : ℕ) : 0 < θ i := div_pos (P.rad_pos _) (P.rad_pos _)
  have hl (i : ℕ) : w i ≤ θ i := by
    change 1 / P.A ^ d i ≤ P.rad (n i) / P.rad (m i)
    exact (div_le_div_iff₀ (by positivity : 0 < P.A^d i) (P.rad_pos _)).mpr
      (by rw [one_mul, mul_comm (P.rad (n i))]; exact P.inv_phase_step (m i) (d i) 0)
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨⟨K, r, φ, n, θ, hr, hr', hp, fun i => (hh i).1,
    fun i => H.time_bound (hh i).2.1, fun i => mul_div_cancel₀ _ (P.rad_pos _).ne', hs,
    squeeze_zero (fun i => (hs i).le) (fun i => ?_) hz,
    squeeze_zero (fun i => div_nonneg ((H.S.test (φ i)).error_nonneg K) (sq_nonneg _))
      (fun i => ?_) hz⟩⟩
  · exact (div_le_iff₀ (P.rad_pos _)).mpr (P.phase_decay_pow (m i) i 0)
  · exact (div_le_iff₀ (sq_pos_of_pos (hs i))).mpr
      ((hh i).2.2.le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hw i).le (hl i) 2) (by positivity)))

end MandelbrotArea.Kurik.Rate.Phases.Landing
