module

public import MandelbrotArea.Translation
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Local bounds on the perturbed return

A target conformal radius R gives an explicit parameter disk.
All estimates hold throughout the disk, including exclusion of
shorter periods. The chart is needed at only one parameter.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


/-- Data used in the parameter comparison. The last two estimates
are on the disk, and everything here is about critical iterates. -/
public structure Protected (c : ℂ) (n : ℕ) (r R : ℝ) : Prop where
  rp : 0 < r
  Rp : 0 < R
  bound : ∀ w ∈ ball c r, ‖critical n w - critical n c‖ ≤ R/2
  derivative : ∀ w ∈ ball c r, ‖dyn w n‖ ≤ 48*‖dyn c n‖
  first : ∀ w ∈ ball c r, ∀ i < n, critical i w ≠ 0

@[expose] public def allowed (c : ℂ) (n : ℕ) (R : ℝ) :=
  R/(16*‖dyn c n‖*weights c n)

namespace Charts

variable {c w u : ℂ} {n : ℕ} {U V : Set ℂ} {φ ψ : ℂ → ℂ}
    (h : Charts c n U V φ ψ) {r s : ℝ}
include h

public lemma target_pos : 0 < ‖deriv ψ 0‖ :=
  norm_pos_iff.mpr (h.target.bij.injOn.deriv_ne_zero isOpen_ball center_mem
    (h.target.analytic _ center_mem))

public lemma reaches_half (hw : dist w c < r) (hu : ‖u‖ < s)
    (room : budget c ‖deriv (tailChart c n U ψ) 0‖ r s n ≤ 1/4) :
    ‖(quad w)^[n] (u+w) - critical n c‖ ≤ ‖deriv ψ 0‖/2 := by
  obtain ⟨x,l,e⟩ := h.translate hw hu room le_rfl
  have m := l.trans room
  have v : ‖x‖ < 1 := by linarith
  have d : track c n U ψ n x = ψ x := h.tail_equation (mem_ball_zero_iff.mpr v)
  rw [← e,d,← h.value]
  refine (Univalent.growth h.target.analytic h.target.bij.injOn v).trans ?_
  rw [div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr v))]
  have y : ‖x‖ ≤ (1-‖x‖)^2/2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left y (norm_nonneg (deriv ψ 0))]

public lemma avoids (hw : dist w c < r) (hs : 0 < s)
    (room : budget c ‖deriv (tailChart c n U ψ) 0‖ r s n ≤ 1/4) (i : ℕ) (hi : i < n) :
    critical i w ≠ 0 := by
  obtain ⟨x,l,e⟩ := h.translate hw (show ‖(0:ℂ)‖ < s by simpa) room hi.le
  have y := l.trans ((budget_mono c h.tail_pos (dist_nonneg.trans_lt hw) hi.le).trans room)
  rw [zero_add] at e
  rw [critical_eq,← e]
  exact h.track_nonzero hi (mem_ball_zero_iff.mpr (by linarith))

public lemma dyn_perturbed (hw : dist w c < r) (hs : 0 < s)
    (room : budget c ‖deriv (tailChart c n U ψ) 0‖ r s n ≤ 1/4) :
    ‖dyn w n‖ ≤ ‖deriv ψ 0‖/s := by
  have m : MapsTo ((quad w)^[n]) (ball w s) (closedBall ((quad w)^[n] w) ‖deriv ψ 0‖) := by
    intro z hz
    have v := h.reaches_half hw (show ‖z-w‖ < s by rwa [← dist_eq_norm,← mem_ball]) room
    have j := h.reaches_half hw (show ‖(0:ℂ)‖ < s by simpa) room
    rw [sub_add_cancel] at v
    rw [zero_add] at j
    rw [mem_closedBall,dist_eq_norm,← sub_sub_sub_cancel_right _ _ (critical n c)]
    exact (norm_sub_le _ _).trans (by linarith)
  have b := Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun z _ ↦ (iterate_entire w n z (mem_univ _)).differentiableAt.differentiableWithinAt) m hs
  rw [(state w w n).2.deriv] at b
  exact b

public theorem parameter_disk :
    Protected c n (allowed c n ‖deriv ψ 0‖) ‖deriv ψ 0‖ := by
  have p := norm_pos_iff.mpr h.nonzero
  have q := h.target_pos
  have v := weights_pos c n
  let s := ‖deriv ψ 0‖/(48*‖dyn c n‖)
  have t := h.tail_pos
  have d := congrArg norm h.tail_deriv
  rw [norm_mul] at d
  have b : 0 < s := by unfold s; positivity
  have room : budget c ‖deriv (tailChart c n U ψ) 0‖ (allowed c n ‖deriv ψ 0‖) s n ≤ 1/4 := by
    rw [budget,allowed]
    unfold s
    rw [← d]
    field_simp
    norm_num
  refine ⟨by unfold allowed; positivity,q,?_,?_,fun _ hw ↦ h.avoids (mem_ball.mp hw) b room⟩
  · intro w hw
    have u := h.reaches_half (mem_ball.mp hw) (show ‖(0:ℂ)‖ < s by simpa) room
    rwa [zero_add,← critical_eq] at u
  · intro w hw
    refine (h.dyn_perturbed (mem_ball.mp hw) b room).trans_eq ?_
    unfold s
    field_simp

end Charts

end
end MandelbrotArea.Periods.Renorm
