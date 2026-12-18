module

public import MandelbrotArea.ReturnBand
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
# Transversality from two consecutive orbit points

For the exact quadratic, (1+2z)² = 1+4(z²+z). In a normalized
return, z is the first critical image and z²+z is close to the
second. Its lower modulus bound is enough to rule out cancellation.
Subsequent iterates amplify the initial surplus.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Annulus

variable {W : Window} {s : ℂ} {i m : ℕ} (r : Annulus W s m)
include r

private lemma model :
    193/125 ≤ ‖1+2*W.Z s 0‖ := by
  have p : 0 < m := lt_of_lt_of_le (by decide) r.length
  have a := r.good.approx s 0 (r.inside.trans (by norm_num)) (by norm_num)
  rw [Window.err,add_zero] at a
  change ‖W.Z s 0 - s‖ ≤ _ at a
  have b := r.good.approx _ _ (r.inside.trans (by norm_num))
    ((r.square p).trans (by norm_num))
  rw [Window.err,← Window.Z_sq] at b
  have k : ‖W.Z s 1 - (W.Z s 0 + W.Z s 0^2)‖ ≤ 1/500 := by
    rw [show W.Z s 1 - (W.Z s 0 + W.Z s 0^2) =
      W.Z s 1 - (s+W.Z s 0^2) - (W.Z s 0-s) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have t : 423/500 ≤ ‖W.Z s 0 + W.Z s 0^2‖ := by
    linarith [(r.range 1 (lt_of_lt_of_le (by decide) r.length)).1,
      norm_sub_norm_le (W.Z s 1) (W.Z s 0 + W.Z s 0^2)]
  have h := norm_sub_le ((1+2*W.Z s 0)^2) (1:ℂ)
  rw [show (1+2*W.Z s 0)^2-1 = 4*(W.Z s 0 + W.Z s 0^2) by ring,
    norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num,norm_pow,norm_one] at h
  nlinarith [norm_nonneg (1+2*W.Z s 0)]

private lemma tangent :
    ‖W.U s 1 - (1+2*W.Z s 0)‖ ≤ 24/1000 := by
  have p : 0 < m := lt_of_lt_of_le (by decide) r.length
  let z := W.Z s 0
  have h := r.good.partial_close r.inside (r.square p)
  have b : ‖W.U s 0 - 1‖ ≤ 1/500 :=
    (r.good.partial_close r.inside (by simp : ‖(0:ℂ)‖ ≤ 12)).1
  have t : ‖W.alpha s (z^2) * W.U s 0 - 1‖ ≤ 41/10000 := by
    rw [show W.alpha s (z^2) * W.U s 0 - 1 =
      (W.alpha s (z^2)-1)*W.U s 0 + (W.U s 0 - 1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    linarith [mul_le_mul h.2 (r.good.U0 r.inside).2 (norm_nonneg _) (by norm_num)]
  rw [W.U_next s 0,Window.factor]
  change ‖W.beta s (z^2) + W.alpha s (z^2) * (2*z) * W.U s 0 - (1+2*z)‖ ≤ _
  rw [show W.beta s (z^2) + W.alpha s (z^2) * (2*z) * W.U s 0 - (1+2*z) =
    (W.beta s (z^2)-1)+2*z*(W.alpha s (z^2)*W.U s 0 - 1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  have v := (r.range _ p).2
  change ‖z‖ ≤ _ at v
  change ‖W.beta s (z^2)-1‖ ≤ _ ∧ _ at h
  nlinarith [h.1,mul_le_mul v t (norm_nonneg _) (by norm_num)]

public lemma first :
    ‖W.V s 1‖/200 + 149/100 ≤ ‖W.U s 1‖ := by
  have t := norm_sub_norm_le (1+2*W.Z s 0) (W.U s 1)
  rw [norm_sub_rev] at t
  have p := (r.factor (i := 0) (lt_of_lt_of_le (by decide) r.length)).2
  rw [W.V_next s 0,norm_mul]
  linarith [r.model,r.tangent,mul_le_mul p (r.good.V0 r.inside).2 (norm_nonneg _) (by norm_num)]

public lemma upper (u : i ≤ m) :
    ‖W.U s i‖ + 149/100 ≤ 13/5 * ‖W.V s i‖ := by
  induction i with
  | zero => linarith [(r.good.V0 r.inside).1,(r.good.U0 r.inside).2]
  | succ i ih =>
    have a := (r.good.partial_bounds r.inside (r.square u)).1.2
    have e := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le u)) (norm_nonneg (W.factor s i))
    rw [Window.V_next,norm_mul,Window.U_next]
    apply le_trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_mul]
    change ‖W.beta s (W.Z s i^2)‖ + ‖W.factor s i‖ * ‖W.U s i‖ + _ ≤ _
    linarith [(r.factor u).1]

public lemma lower (p : 0 < i) (u : i ≤ m) :
    ‖W.V s i‖/200 + 149/100 ≤ ‖W.U s i‖ := by
  induction i,p using Nat.le_induction with
  | base => exact r.first
  | succ i hi ih =>
    have a := (r.good.partial_bounds r.inside (r.square u)).1.2
    have e := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le u)) (norm_nonneg (W.factor s i))
    have t := norm_sub_le (W.U s (i+1)) (W.beta s (W.Z s i^2))
    have b : W.U s (i+1) = W.beta s (W.Z s i^2) + W.factor s i * W.U s i := W.U_next _ _
    rw [show W.U s (i+1)-W.beta s (W.Z s i^2) = W.factor s i * W.U s i from
      sub_eq_iff_eq_add'.mpr b,norm_mul] at t
    rw [Window.V_next,norm_mul]
    linarith [(r.factor u).1]

end Annulus

end
end MandelbrotArea.Periods.Renorm
