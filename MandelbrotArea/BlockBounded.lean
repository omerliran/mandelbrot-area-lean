module

public import MandelbrotArea.BlockOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A common complex neighborhood of a long critical return

Parameter and squared dynamical perturbations of size 1/(100·5^m)
follow the expanding block. Its final image stays bounded, and every
intermediate point stays away from the critical point.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

@[expose] public def radius (m : ℕ) : ℝ := 1/(100*5^m)

public lemma radius_pos (m : ℕ) : 0 < radius m := by unfold radius; positivity

public lemma scale_bound {i m : ℕ} (hi : i ≤ m) : 5^i*radius m ≤ 1/100 := by
  rw [radius,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) hi]

public lemma radius_le (m : ℕ) : radius m ≤ 1/100 := by simpa using scale_bound (Nat.zero_le m)

namespace Window.Landing

variable {W : Window} {m : ℕ} {s w u : ℂ}
variable (h : W.Landing m s) (g : W.Good)
include h

public lemma shifted (hw : ‖w‖ ≤ radius m) : ‖s+w‖ ≤ 3 := by
  linarith [norm_add_le s w,h.near.norm,radius_le m]

include g

public lemma shadow (hw : ‖w‖ ≤ radius m) (hu : ‖u‖ ≤ radius m) {i : ℕ} (hi : i ≤ m) :
    ‖W.spine (s+w) u i - W.spine s 0 i‖ + radius m ≤ 4*(5^i*radius m) := by
  induction i with
  | zero =>
    have e := g.lipschitz (h.shifted hw) (by linarith [h.near.norm] : ‖s‖ ≤ 3)
      (by linarith [radius_le m] : ‖u‖ ≤ 12) (by norm_num : ‖(0:ℂ)‖ ≤ 12)
    rw [add_sub_cancel_left,sub_zero] at e
    rw [spine_zero,spine_zero,show W.flat (s+w) u - W.flat s 0 =
      w+u+(W.err (s+w,u)-W.err (s,0)) by simp [err]; ring,pow_zero,one_mul]
    linarith [norm_add_le w u,norm_add_le (w+u) (W.err (s+w,u)-W.err (s,0)),radius_pos m]
  | succ i ih =>
    specialize ih (by omega)
    let x := W.spine (s+w) u i
    let y := W.spine s 0 i
    have a : ‖y‖ ≤ 9/4 := (h.visit.middle g (i := i) hi).2
    have b : ‖x‖ ≤ 23/10 := by
      change ‖x-y‖+_ ≤ _ at ih
      linarith [norm_sub_norm_le x y,scale_bound (i := i) (m := m) (by omega),radius_pos m]
    have t := g.F_upper (h.shifted hw) (by linarith [h.near.norm] : ‖s‖ ≤ 3)
      (by linarith : ‖x‖ ≤ 3) (by linarith : ‖y‖ ≤ 3)
    rw [add_sub_cancel_left] at t
    have l : 501/500*‖x+y‖ ≤ 5 := by linarith [norm_add_le x y]
    rw [spine_next,spine_next,pow_succ]
    change ‖W.F (s+w) x-W.F s y‖+_ ≤ _
    change ‖x-y‖+_ ≤ _ at ih
    nlinarith [mul_le_mul_of_nonneg_right l (norm_nonneg (x-y)),radius_pos m]

public lemma follows (hw : ‖w‖ ≤ radius m) (hu : ‖u‖ ≤ radius m) {i : ℕ} (hi : i ≤ m) :
    1 ≤ ‖W.spine (s+w) u i‖ ∧ ‖W.spine (s+w) u i‖ ≤ 3 := by
  have t := h.shadow g hw hu hi
  obtain ⟨lo,up⟩ := h.visit.range g hi
  have k := norm_sub_norm_le (W.spine s 0 i) (W.spine (s+w) u i)
  rw [norm_sub_rev] at k
  constructor <;> linarith [scale_bound hi,radius_pos m,
    norm_sub_norm_le (W.spine (s+w) u i) (W.spine s 0 i)]

public theorem bounded (hw : ‖w‖ ≤ radius m) (hu : ‖u‖ ≤ radius m) :
    ‖W.spine (s+w) u (m+1)‖ ≤ 1 := by
  let x := W.spine (s+w) u m
  let y := W.spine s 0 m
  have a : ‖x‖ ≤ 3 := (h.follows g hw hu le_rfl).2
  have b : ‖y‖ ≤ 3 := by
    change ‖W.spine s 0 m‖ ≤ 3
    linarith [(h.visit.range g le_rfl).2]
  have t := g.F_upper (h.shifted hw) (by linarith [h.near.norm] : ‖s‖ ≤ 3) a b
  have e : W.F s y = 0 := (W.spine_next s 0 m).symm.trans h.finish
  rw [add_sub_cancel_left,e,sub_zero] at t
  have d : ‖x-y‖ ≤ 1/25 := by
    unfold x y
    linarith [h.shadow g hw hu le_rfl,scale_bound (i := m) le_rfl,radius_pos m]
  have l : ‖x+y‖ ≤ 6 := by linarith [norm_add_le x y]
  rw [spine_next]
  change ‖W.F (s+w) x‖ ≤ 1
  nlinarith [mul_le_mul_of_nonneg_left d (norm_nonneg (x+y)),radius_le m]

end Window.Landing

end
end MandelbrotArea.Periods.Renorm
