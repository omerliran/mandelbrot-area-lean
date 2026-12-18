module

public import MandelbrotArea.BackwardCascade
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Comparing two nearby orbits until their first return
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

variable {H : ℝ}

public lemma confined (h : 4 ≤ H) (k : ‖c‖ ≤ (H/2)^2-H/2)
    (y : ‖(quad c)^[n] z‖ ≤ H/2) : ‖z‖ ≤ H/2 := by
  induction n generalizing z with
  | zero => exact y
  | succ n ih =>
    rw [iterate_succ_apply] at y
    have t := ih y
    have u := norm_sub_le (quad c z) c
    rw [quad,add_sub_cancel_right,norm_pow] at u
    unfold quad at t
    exact le_of_sq_le_sq (by linarith only [u,t,k]) (by linarith)

public lemma grow (a : ‖y‖ ≤ H/2) (k : 4 ≤ H) (b : 0 ≤ r) (l : r ≤ 1)
    (e : dist x y ≤ r*(1+r)) : dist (quad c x) (quad c y) ≤ H*r*(1+H*r) := by
  have d : 0 ≤ H := by linarith
  have y' : ‖x+y‖ ≤ H+dist x y := by
    have u := dist_triangle x y 0
    rw [dist_zero_right,dist_zero_right] at u
    linarith only [norm_add_le x y,a,u]
  have v : dist x y ≤ 2*r := by nlinarith only [e,mul_nonneg b (sub_nonneg.mpr l)]
  rw [quad,quad,dist_eq_norm,add_sub_add_right_eq_sub,
    show x^2-y^2 = (x-y)*(x+y) by ring,norm_mul,← dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left y' dist_nonneg).trans ?_
  have q : H+4 ≤ H^2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right q (sq_nonneg r),
    mul_le_mul_of_nonneg_left e d,pow_le_pow_left₀ dist_nonneg v 2]

public lemma growth (h : 4 ≤ H) (k : ‖c‖ ≤ (H/2)^2-H/2)
    (p : ‖(quad c)^[n] y‖ ≤ H/2) (d : 0 ≤ r)
    (u : H^n*r ≤ 1) (f : dist x y ≤ r) :
    dist ((quad c)^[n] x) ((quad c)^[n] y) ≤ H^n*r*(1+H^n*r) := by
  have b : 1 ≤ H := by linarith
  have v := one_pos.trans_le b
  have g (i : ℕ) (j : i ≤ n) :
      dist ((quad c)^[i] x) ((quad c)^[i] y) ≤ H^i*r*(1+H^i*r) := by
    induction i with
    | zero =>
      rw [iterate_zero_apply,iterate_zero_apply,pow_zero,one_mul]
      nlinarith only [f,sq_nonneg r]
    | succ i ih =>
      have y' : ‖(quad c)^[i] y‖ ≤ H/2 := confined h k (n := n-i)
        (by rw [← iterate_add_apply,Nat.sub_add_cancel (by omega : i ≤ n)]; exact p)
      have o : H^i*r ≤ 1 :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (by omega : i ≤ n)) d).trans u
      rw [iterate_succ_apply',iterate_succ_apply',pow_succ',mul_assoc H (H^i) r]
      exact grow y' h (by positivity) o (ih (by omega))
  exact g n le_rfl

end
end MandelbrotArea.Periods.Backward
