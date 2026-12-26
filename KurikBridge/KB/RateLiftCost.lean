module

public import KB.RateDustUniform
public import KB.PhaseInverseGeometry

/-!
# Uniform continuation over finite disk chains

Start with a single regular preimage and continue one step at a time.
Only the value of each new preimage and its derivative are needed.
No condition on monodromy of the union of disks enters the proof.
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

def liftCost (F : ℂ → ℂ) (v : ℂ) : ℝ :=
  ‖v‖ + (‖deriv F v‖ + ‖deriv F v‖⁻¹)

theorem liftCost_nonneg (F : ℂ → ℂ) (v : ℂ) : 0 ≤ liftCost F v := by
  unfold liftCost
  positivity

structure DiskLifts (F : ℂ → ℂ) (E : Set ℂ) : Prop where
  diff : Differentiable ℂ F
  lift : ∀ {v : ℂ} {R : ℝ}, 0 < R → ball (F v) R ⊆ Eᶜ →
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (F v) R) ∧
      LeftInvOn F G (ball (F v) R) ∧ G (F v) = v

variable {F G : ℂ → ℂ} {E : Set ℂ} {a v w : ℂ} {r : ℝ}

theorem lift_deriv_eq (hd : Differentiable ℂ F)
    (hg : DifferentiableOn ℂ G (ball a r)) (hi : LeftInvOn F G (ball a r))
    (hw : w ∈ ball a r) : ‖deriv F (G w)‖ = ‖deriv G w‖⁻¹ := by
  have hc := (hd (G w)).hasDerivAt.comp w
    (hg.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have he : (F ∘ G) =ᶠ[𝓝 w] id :=
    eventually_of_mem (isOpen_ball.mem_nhds hw) fun _ hu => hi hu
  have h := congrArg (fun t : ℂ => ‖t‖)
    (hc.unique ((hasDerivAt_id w).congr_of_eventuallyEq he))
  exact eq_inv_of_mul_eq_one_left (by simpa only [norm_mul, norm_one] using h)

theorem lift_cost_eq (hd : Differentiable ℂ F)
    (hg : DifferentiableOn ℂ G (ball a r)) (hi : LeftInvOn F G (ball a r))
    (hw : w ∈ ball a r) :
    liftCost F (G w) = ‖G w‖ + (‖deriv G w‖⁻¹ + ‖deriv G w‖) := by
  rw [liftCost, lift_deriv_eq hd hg hi hw, inv_inv]

theorem DiskLifts.step (L : DiskLifts F E) (hr : 0 < r) (hs : r ≤ 1)
    (hc : ball (F v) (2*r) ⊆ Eᶜ) (hw : dist w (F v) < r) :
    ∃ u : ℂ, F u = w ∧ liftCost F u ≤ 128 * liftCost F v := by
  have h2 : 0 < 2*r := by positivity
  obtain ⟨G, hd, hi, hg⟩ := L.lift h2 hc
  have hw' : w ∈ ball (F v) (2*r) := mem_ball.mpr (by linarith)
  have hv := mem_ball_self (x := F v) h2
  have hi' := hi.injOn
  have hd0 := MLC.koebe.deriv_ne h2 hd hi'
  obtain ⟨hup, hlo⟩ := MLC.koebe.dist h2 hd hi' (ρ := 1/2) (by norm_num)
    (w := w) (by rw [← dist_eq_norm]; linarith)
  norm_num at hup hlo
  have hl : ‖deriv G w‖⁻¹ ≤ 64 * ‖deriv G (F v)‖⁻¹ := by
    have hw0 : 0 < ‖deriv G w‖ := by linarith
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hw0 hd0, one_mul]
    exact hlo
  have hv' : w ∈ ball (F v) (2*r/2) := mem_ball.mpr (by linarith)
  have hG := inverse_upper_growth h2 hd hi' hv' (mem_ball_self (by positivity))
  have hb := hG.trans (mul_le_of_le_one_right (by positivity) (hw.le.trans hs))
  have hn := dist_triangle (G w) (G (F v)) 0
  rw [dist_zero_right, dist_zero_right] at hn
  refine ⟨G w, hi hw', ?_⟩
  have he := lift_cost_eq L.diff hd hi hv
  rw [hg] at he
  rw [lift_cost_eq L.diff hd hi hw', he]
  rw [hg] at hn hb
  linarith [norm_nonneg v, inv_nonneg.mpr hd0.le]

theorem DiskLifts.chain (L : DiskLifts F E) (C : DiskChain)
    (h : C.Fits E (F v) w) :
    ∃ u : ℂ, F u = w ∧ liftCost F u ≤ 128^(C.n+2) * liftCost F v := by
  have reach (j : ℕ) (hj : j ≤ C.n) : ∃ u, F u = C.z j ∧
      liftCost F u ≤ 128^(j+1) * liftCost F v := by
    induction j with
    | zero =>
      have sub : ball (F v) (2*C.r) ⊆ Eᶜ := by
        apply Subset.trans _ (h.2.2 0 (Nat.zero_le _))
        exact (ball_subset_ball' (by linarith [C.pos, h.1] :
          2*C.r + dist (F v) (C.z 0) ≤ 4*C.r)).trans ball_subset_closedBall
      simpa only [zero_add, pow_one] using L.step C.pos C.le_one sub
        (show dist (C.z 0) (F v) < C.r from (dist_comm _ _).trans_lt h.1)
    | succ j ih =>
      obtain ⟨u, hu, hb⟩ := ih (by omega)
      have sub : ball (F u) (2*C.r) ⊆ Eᶜ := by
        rw [hu]
        exact ((ball_subset_ball (by linarith [C.pos] : 2*C.r ≤ 4*C.r)).trans
          ball_subset_closedBall).trans (h.2.2 j (by omega))
      obtain ⟨q, hq, hq'⟩ := L.step C.pos C.le_one sub
        (show dist (C.z (j+1)) (F u) < C.r by rw [hu]; exact C.step j hj)
      refine ⟨q, hq, hq'.trans ?_⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (by norm_num)
  obtain ⟨u, hu, hb⟩ := reach C.n le_rfl
  have sub : ball (F u) (2*C.r) ⊆ Eᶜ := by
    rw [hu]
    exact ((ball_subset_ball (by linarith [C.pos] : 2*C.r ≤ 4*C.r)).trans
      ball_subset_closedBall).trans (h.2.2 C.n le_rfl)
  obtain ⟨q, hq, hq'⟩ := L.step C.pos C.le_one sub
    (show dist w (F u) < C.r by rw [hu]; exact h.2.1)
  refine ⟨q, hq, hq'.trans ?_⟩
  rw [pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

end MandelbrotArea.Kurik.Rate
