module

public import MandelbrotArea.VisitCompression
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Sharp control of the new scale

Exponential compression makes the accumulated loss from replacing
each divided difference by its derivative less than one percent.
The resulting scale estimate has no period-dependent factor.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Visits

variable {W : Window} {s : ℂ} {m i : ℕ} (v : Visits W s m)
include v

public lemma small : W.reach s m ≤ 1/400 :=
  (le_mul_of_one_le_left v.reach_nn (by simp)).trans v.compressed

public lemma init_precise (k : ℕ) :
    (1-4*W.reach s m)*‖W.V s 0‖*‖W.centralVisit s m k‖^2 ≤ W.spread s m k 0 := by
  let x := W.centralVisit s m k
  have a : ‖x‖^2 ≤ W.reach s m :=
    by
      have l : ‖x‖ ≤ W.reach s m := v.reaches k
      nlinarith [v.small,norm_nonneg x]
  have h := v.good.taylor v.inside (by norm_num : ‖(0:ℂ)‖ ≤ 12)
    (show ‖(0:ℂ)‖ + ‖x^2‖ < 1 by rw [norm_zero,norm_pow]; linarith [v.small])
  rw [add_zero,zero_add,mul_zero,zero_add,norm_zero,zero_add,norm_pow,norm_sub_rev] at h
  have t := norm_sub_norm_le (W.alpha s 0*x^2) (W.flat s (x^2) - W.flat s 0)
  rw [norm_mul,norm_pow] at t
  change (1-4*W.reach s m)*‖W.alpha s 0‖*‖x‖^2 ≤ ‖W.flat s (x^2)-W.flat s 0‖
  have b : 99/100 ≤ ‖W.alpha s 0‖ := (v.good.V0 v.inside).1
  linarith [mul_le_mul_of_nonneg_right a (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_left b (mul_nonneg v.reach_nn (sq_nonneg ‖x‖)),
    mul_nonneg v.reach_nn (sq_nonneg ‖x‖)]

public lemma step_precise (k : ℕ) (p : i < m) :
    (1-4*W.reach s m)*‖W.factor s i‖ * W.spread s m k i ≤ W.spread s m k (i+1) := by
  let y := W.track s m k i
  let z := W.Z s i
  have d : ‖y-z‖ ≤ 2*W.reach s m := v.backward k p.le
  have a : ‖y^2-z^2‖ ≤ 6*‖y-z‖ := by
    rw [sq_sub_sq,norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
      ((add_le_add (v.track_norm k i) (v.range i p).2).trans (by norm_num))) (norm_nonneg _)
  have h := v.good.taylor v.inside (v.square p) (show ‖(0:ℂ)‖ + ‖y^2-z^2‖ < 1 by
    rw [norm_zero]; linarith [v.small])
  change ‖W.flat (s+0) (z^2+(y^2-z^2)) - W.flat s (z^2) -
    (_*0 + W.alpha s (z^2)*(y^2-z^2))‖ ≤ _ at h
  rw [add_zero,add_sub_cancel,mul_zero,zero_add,norm_zero,zero_add] at h
  have t : ‖W.flat s (y^2) - W.flat s (z^2) - W.factor s i*(y-z)‖ ≤ 2*‖y-z‖^2 := by
    have u : W.factor s i = W.alpha s (z^2)*(2*z) := rfl
    rw [u,show W.flat s (y^2) - W.flat s (z^2) - W.alpha s (z^2)*(2*z)*(y-z) =
      (W.flat s (y^2)-W.flat s (z^2)-W.alpha s (z^2)*(y^2-z^2)) +
        W.alpha s (z^2)*(y-z)^2 by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_pow]
    have b : ‖W.alpha s (z^2)‖ ≤ 101/100 := (v.good.partial_bounds v.inside (v.square p)).2.2
    linarith [pow_le_pow_left₀ (norm_nonneg _) a 2,
      mul_le_mul_of_nonneg_right b (sq_nonneg ‖y-z‖),sq_nonneg ‖y-z‖]
  have r := norm_sub_norm_le (W.factor s i*(y-z)) (W.flat s (y^2)-W.flat s (z^2))
  rw [norm_sub_rev (W.factor s i*(y-z)),norm_mul] at r
  unfold Window.spread
  rw [Window.track_next,Window.Z_sq]
  change _ * ‖y-z‖ ≤ ‖W.flat s (y^2)-W.flat s (z^2)‖
  linarith [mul_le_mul_of_nonneg_right d (norm_nonneg (y-z)),
    mul_le_mul_of_nonneg_right (show 1 ≤ ‖W.factor s i‖ by linarith [(v.factor p).1])
      (mul_nonneg v.reach_nn (norm_nonneg (y-z)))]

public lemma distortion (k : ℕ) (p : i ≤ m) :
    (1-4*(i+1)*W.reach s m)*‖W.V s i‖*‖W.centralVisit s m k‖^2 ≤ W.spread s m k i := by
  induction i with
  | zero => simpa using v.init_precise k
  | succ i ih =>
    apply le_trans _ (v.step_precise k p)
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le p))
      (mul_nonneg (by linarith [v.small]) (norm_nonneg _)))
    rw [Nat.cast_succ,Window.V_next,norm_mul]
    have h : 0 ≤ ((i:ℝ)+1)*W.reach s m^2*‖W.factor s i‖*‖W.V s i‖*‖W.centralVisit s m k‖^2 :=
      by positivity
    linarith

public theorem scale : ‖W.V s m‖ * W.reach s m ≤ 21/10 := by
  have p := v.V_pos le_rfl
  have a : 99/100 ≤ 1-4*(m+1)*W.reach s m := by linarith [v.compressed]
  have b := v.square_bound (show 0 < 99/100*‖W.V s m‖ by positivity) (fun k ↦
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a p.le) (sq_nonneg _)).trans
      ((v.distortion k le_rfl).trans (v.finish k)))
  linarith

public lemma next_mark : ‖mark (W.param s) (W.q*(m+1)) 1‖ ≤ 21/10 := by
  rw [W.final_mark,norm_mul,W.Z_last]
  exact (mul_le_mul_of_nonneg_left (v.reaches 1) (norm_nonneg _)).trans v.scale

end Visits

end
end MandelbrotArea.Periods.Renorm
