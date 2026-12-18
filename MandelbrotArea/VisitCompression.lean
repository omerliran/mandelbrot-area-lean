module

public import MandelbrotArea.CentralVisits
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
# Exponential compression of central visits

A large central radius would amplify all differences by at least
1.06 on each pass. Once the radius is small, induction backwards
from the last pass improves the factor to 1.2.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Window.Good

variable {W : Window} {s x y : ℂ}

public lemma reverse (g : W.Good) (p : ‖s‖ ≤ 3) (u : ‖x‖ ≤ 12) (v : ‖y‖ ≤ 12) :
    499/500 * ‖x-y‖ ≤ ‖W.flat s x - W.flat s y‖ := by
  have k := g.lipschitz p p u v
  rw [sub_self,norm_zero,zero_add,Window.err,Window.err] at k
  rw [show W.flat s x - (s+x) - (W.flat s y - (s+y)) =
    W.flat s x - W.flat s y - (x-y) by ring,norm_sub_rev] at k
  linarith [norm_sub_norm_le (x-y) (W.flat s x - W.flat s y)]

end Window.Good

namespace Visits

variable {W : Window} {s : ℂ} {m i : ℕ} (v : Visits W s m)
include v

public lemma central_sq (k : ℕ) : ‖W.centralVisit s m k ^ 2‖ ≤ 12 := by
  have h : ‖W.centralVisit s m k‖ ≤ 3 := v.all _
  rw [norm_pow]
  nlinarith [norm_nonneg (W.centralVisit s m k)]

public lemma start (k : ℕ) :
    99/100*‖W.centralVisit s m k‖^2 ≤ W.spread s m k 0 := by
  have h := v.good.reverse v.inside (v.central_sq k) (by norm_num : ‖(0:ℂ)‖ ≤ 12)
  rw [sub_zero,norm_pow] at h
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (99:ℝ)/100 ≤ 499/500) (sq_nonneg _)) h

public lemma step (k : ℕ) (p : i < m) :
    499/500 * ‖W.Z s i + W.track s m k i‖ * W.spread s m k i ≤ W.spread s m k (i+1) := by
  have h := v.good.reverse v.inside (v.track_sq k i) (v.square p)
  rw [sq_sub_sq,norm_mul,add_comm (W.track s m k i),← mul_assoc] at h
  unfold Window.spread
  rw [Window.track_next,Window.Z_sq]
  exact h

public lemma basic (k : ℕ) (p : i < m) :
    (82/100 + 96/100*W.reach s m) * W.spread s m k i ≤ W.spread s m k (i+1) := by
  apply le_trans _ (v.step k p)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith [v.sum_bound k p,(v.range i p).1,v.reach_nn]

private lemma radius {a : ℝ} (p : 0 < a)
    (e : ∀ (k i : ℕ), i < m → a*W.spread s m k i ≤ W.spread s m k (i+1)) :
    a^m * (99/100) * W.reach s m ≤ 2 := by
  apply v.square_bound (by positivity)
  intro k
  have b (j : ℕ) (t : j ≤ m) :
      a^j * (99/100) * ‖W.centralVisit s m k‖^2 ≤ W.spread s m k j := by
    induction j with
    | zero => simpa using v.start k
    | succ j ih =>
      apply le_trans _ (e k j t)
      rw [pow_succ',mul_assoc a _ _,mul_assoc a _ _]
      exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le t)) p.le
  exact (b m le_rfl).trans (v.finish k)

public lemma quarter : W.reach s m < 1/4 := by
  by_contra! d
  have t := v.radius (by norm_num : (0:ℝ) < 106/100) (fun k i u ↦
    le_trans (mul_le_mul_of_nonneg_right (by linarith : (106:ℝ)/100 ≤
      82/100 + 96/100*W.reach s m) (norm_nonneg _)) (v.basic k u))
  have l : 10 ≤ (106/100:ℝ)^m := le_trans (by norm_num)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 106/100) v.length)
  nlinarith

public lemma improve (k : ℕ) (p : i < m) (u : W.spread s m k (i+1) ≤ 2*W.reach s m) :
    6/5 * W.spread s m k i ≤ W.spread s m k (i+1) := by
  have b : W.spread s m k i ≤ 12/25 := by
    apply (mul_le_mul_iff_right₀
      (show 0 < 82/100+96/100*W.reach s m by linarith [v.reach_nn])).mp
    exact (v.basic k p).trans (u.trans (by linarith [v.quarter]))
  have d := norm_sub_le (W.Z s i + W.track s m k i) (W.track s m k i-W.Z s i)
  rw [show W.Z s i + W.track s m k i - (W.track s m k i-W.Z s i) = 2*W.Z s i by ring,
    norm_mul,show ‖(2:ℂ)‖=2 by norm_num] at d
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (v.step k p)
  unfold Window.spread at b
  linarith [(v.range i p).1]

public lemma backward (k : ℕ) (p : i ≤ m) : W.spread s m k i ≤ 2*W.reach s m := by
  induction p using Nat.decreasingInduction with
  | self => exact v.finish k
  | of_succ i p ih =>
    have a := v.improve k p ih
    linarith [v.reach_nn]

public lemma compressed : ((m:ℝ)+1)*W.reach s m ≤ 1/400 := by
  have t := v.radius (by norm_num : (0:ℝ) < 6/5) fun k i u ↦ v.improve k u (v.backward k u)
  have d : 1000*((m:ℝ)+1) ≤ (6/5:ℝ)^m := by
    have r := v.length
    clear t v
    induction m,r using Nat.le_induction with
    | base => norm_num
    | succ m l ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith [show (64:ℝ) ≤ m by exact_mod_cast l]
  linarith [mul_le_mul_of_nonneg_right d v.reach_nn]

end Visits

end
end MandelbrotArea.Periods.Renorm
