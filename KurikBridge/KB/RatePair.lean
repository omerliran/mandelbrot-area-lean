module

public import KB.RateTail

/-!
# Two comparable regular tails with opposite targets

After the affine parameter change, both domains are disks about zero.
The first branch vanishes there. The second stays away from zero at
the center, quantitatively, by the quarter theorem.
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

theorem DiskLifts.chart {F : ℂ → ℂ} {E : Set ℂ} (L : DiskLifts F E)
    {v a e : ℂ} {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (hv : F v = a) (he : ‖e‖ = 1) (hc : liftCost F v ≤ B) (hs : ball a R ⊆ Eᶜ) :
    ∃ U : ℂ → ℂ, DifferentiableOn ℂ U (ball 0 R) ∧ InjOn U (ball 0 R) ∧
      U 0 = v ∧ (∀ z ∈ ball (0 : ℂ) R, F (U z) = a + e*z) ∧
      ‖U 0‖ ≤ B ∧ 1/B ≤ ‖deriv U 0‖ ∧ ‖deriv U 0‖ ≤ B := by
  obtain ⟨G, hd, hi, hg⟩ := L.lift (v := v) hR (by rwa [hv])
  rw [hv] at hd hi hg
  let p := fun z : ℂ => a + e*z
  have p0 : p 0 = a := by simp [p]
  have hm : MapsTo p (ball (0 : ℂ) R) (ball a R) := by
    intro z hz
    rw [mem_ball_iff_norm, show p z = a + e*z from rfl, add_sub_cancel_left, norm_mul, he, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hin : Injective p := fun _ _ h => mul_left_cancel₀
    (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)) (add_left_cancel h)
  have hp : HasDerivAt p e 0 := by
    simpa [p] using ((hasDerivAt_id (0 : ℂ)).const_mul e).const_add a
  have hslope : ‖deriv (G ∘ p) 0‖ = ‖deriv G a‖ := by
    have hga := (hd.differentiableAt (isOpen_ball.mem_nhds (hm (mem_ball_self hR)))).hasDerivAt
    rw [(hga.comp 0 hp).deriv, norm_mul, he, mul_one, p0]
  have hcost := lift_cost_eq L.diff hd hi (mem_ball_self hR)
  rw [hg] at hcost
  rw [hcost] at hc
  have hn := norm_nonneg (deriv G a)
  have ht := inv_nonneg.mpr hn
  have hlow : 1/B ≤ ‖deriv G a‖ := by
    have hpos := MLC.koebe.deriv_ne hR hd hi.injOn
    rw [one_div, inv_le_comm₀ hB hpos]
    linarith [norm_nonneg v]
  have heq : (G ∘ p) 0 = v := by rw [comp_apply, p0, hg]
  refine ⟨G ∘ p, hd.comp (by unfold p; fun_prop) hm, hi.injOn.comp hin.injOn hm,
    heq, fun z hz => hi (hm hz), ?_⟩
  rw [heq, hslope]
  exact ⟨by linarith, hlow, by linarith [norm_nonneg v]⟩

namespace Phases
variable {c : ℂ} (P : Phases c)

structure Branches (n : ℕ) (B : ℝ) where
  X : ℂ → ℂ
  Y : ℂ → ℂ
  dx : DifferentiableOn ℂ X (ball 0 P.clearance)
  dy : DifferentiableOn ℂ Y (ball 0 P.clearance)
  ix : InjOn X (ball 0 P.clearance)
  iy : InjOn Y (ball 0 P.clearance)
  xt : ∀ z ∈ ball (0 : ℂ) P.clearance, P.tailPoly n (X z) = P.endpoint n + z
  yt : ∀ z ∈ ball (0 : ℂ) P.clearance, P.tailPoly n (Y z) = -(P.endpoint n + z)
  x0 : X 0 = 0
  y0 : P.clearance * (1/B) / 4 ≤ ‖Y 0‖
  yb : ‖Y 0‖ ≤ B
  xr : 1/B ≤ ‖deriv X 0‖
  yr : 1/B ≤ ‖deriv Y 0‖
  xs : ‖deriv X 0‖ ≤ B
  ys : ‖deriv Y 0‖ ≤ B

theorem opposite_ne (n : ℕ) {z : ℂ} (hz : z ∈ ball (0:ℂ) P.clearance) :
    P.endpoint n ≠ -(P.endpoint n + z) := by
  intro h
  have he : z = -(2 * P.endpoint n) := by linear_combination h
  have hb := (P.clearance_le.trans (P.endpoint_size n).1)
  rw [mem_ball_zero_iff, he, norm_neg, norm_mul, Complex.norm_ofNat] at hz
  linarith [P.clearance_pos]

theorem uniform_branches :
    ∃ B : ℝ, 0 < B ∧ Nonempty (∀ n : ℕ, P.Branches n B) := by
  obtain ⟨B, hB, hb, ho⟩ := P.exists_ordinary
  refine ⟨B, hB, ?_⟩
  suffices H : ∀ n, Nonempty (P.Branches n B) from ⟨fun n => Classical.choice (H n)⟩
  intro n
  obtain ⟨v, hv, hvb⟩ := ho n
  obtain ⟨X, dx, ix, x0, hx, _, xr, xs⟩ :=
    (P.tail_lifts n).chart P.clearance_pos hB (P.tail_at_zero n) (e := 1)
      (by simp) ((P.cost_zero n).trans hb) (P.endpoint_disk n (P.earlier_left n))
  obtain ⟨Y, dy, iy, _, hy, yb, yr, ys⟩ :=
    (P.tail_lifts n).chart P.clearance_pos hB hv (e := -1)
      (by simp) hvb (P.endpoint_disk n (P.earlier_right n))
  have hyt (z : ℂ) (hz : z ∈ ball (0 : ℂ) P.clearance) :
      P.tailPoly n (Y z) = -(P.endpoint n + z) := by rw [hy z hz]; ring
  refine ⟨⟨X, Y, dx, dy, ix, iy, fun z hz => by rw [hx z hz, one_mul], hyt, x0, ?_,
    yb, xr, yr, xs, ys⟩⟩
  by_contra! h
  have h' : (0:ℂ) ∈ ball (Y 0) (P.clearance * ‖deriv Y 0‖ / 4) := by
    rw [mem_ball, dist_zero_left]
    exact h.trans_le (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left yr P.clearance_pos.le) (by norm_num))
  obtain ⟨z, hz, he⟩ := MLC.koebe.quarter P.clearance_pos dy iy h'
  exact P.opposite_ne n hz ((P.tail_at_zero n).symm.trans
    ((congrArg (P.tailPoly n) he).symm.trans (hyt z hz)))

end Phases
end MandelbrotArea.Kurik.Rate
