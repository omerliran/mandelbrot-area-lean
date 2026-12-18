module

public import MandelbrotArea.PrimitiveNests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Separating parameters through the forward orbit

For two parameters with the same itinerary the distance at the last
iterate expands by at least (10/3)^m/2. No derivative assumption is
made on the two parameters.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Window.Visit

variable {W : Window} {m : ℕ} {s w : ℂ} (p : W.Visit m s) (r : W.Visit m w) (g : W.Good)
include p r g

private lemma first :
    2*‖s-w‖ ≤ ‖W.spine s 0 1-W.spine w 0 1‖ := by
  rw [spine_second,spine_second,iterate_zero_apply,iterate_zero_apply]
  have h := g.second_diff p.near r.near
  have t := norm_sub_le (W.second s-W.second w+3*(s-w)) (W.second s-W.second w)
  rw [add_sub_cancel_left,norm_mul,show ‖(3:ℂ)‖=3 by norm_num] at t
  linarith [norm_nonneg (s-w)]

private lemma next {i : ℕ} (hi : i+1 < m) :
    10/3*‖W.spine s 0 (i+1)-W.spine w 0 (i+1)‖ ≤
      ‖W.spine s 0 (i+2)-W.spine w 0 (i+2)‖ + 11/10*‖s-w‖ := by
  let x := W.spine s 0 (i+1)
  let y := W.spine w 0 (i+1)
  have x0 : Right x := p.later _ (by omega)
  have y0 : Right y := r.later _ (by omega)
  have u : ‖x-2‖ ≤ 1/4 := p.tight g x0 (by unfold x; rw [← spine_next]; exact p.later _ hi)
  have v : ‖y-2‖ ≤ 1/4 := r.tight g y0 (by unfold y; rw [← spine_next]; exact r.later _ hi)
  have l : 7/2 ≤ ‖x+y‖ := by
    have a := norm_sub_norm_le (4:ℂ) (x+y)
    rw [norm_sub_rev,show x+y-4=(x-2)+(y-2) by ring,show ‖(4:ℂ)‖=4 by norm_num] at a
    linarith [norm_add_le (x-2) (y-2)]
  have t := g.F_lower (by linarith [p.near.norm] : ‖s‖ ≤ 3)
    (by linarith [r.near.norm] : ‖w‖ ≤ 3) (by linarith [x0.norm] : ‖x‖ ≤ 3)
    (by linarith [y0.norm] : ‖y‖ ≤ 3)
  rw [spine_next _ s 0 (i+1),spine_next _ w 0 (i+1)]
  change 10/3*‖x-y‖ ≤ ‖W.F s x-W.F w y‖ + _
  nlinarith [mul_le_mul_of_nonneg_right l (norm_nonneg (x-y)),norm_nonneg (x-y),norm_nonneg (s-w)]

public lemma separation (l : 0 < m) :
    (10/3:ℝ)^m*‖s-w‖ ≤ 2*‖W.spine s 0 (m+1)-W.spine w 0 (m+1)‖ := by
  have t (i : ℕ) (hi : i < m) :
      ((10/3:ℝ)^i+1)*‖s-w‖ ≤ ‖W.spine s 0 (i+1)-W.spine w 0 (i+1)‖ := by
    induction i with
    | zero => simpa [one_add_one_eq_two] using p.first r g
    | succ i ih =>
      rw [pow_succ]
      linarith [p.next r g hi,ih (by omega),norm_nonneg (s-w)]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  have u := g.expand p.near r.near (p.later i (by omega)) (r.later i (by omega))
  rw [← spine_next,← spine_next] at u
  rw [pow_succ]
  linarith [t i (by omega),norm_nonneg (s-w),
    show 0 ≤ (10/3:ℝ)^i*‖s-w‖ by positivity]

end Window.Visit

end
end MandelbrotArea.Periods.Renorm
