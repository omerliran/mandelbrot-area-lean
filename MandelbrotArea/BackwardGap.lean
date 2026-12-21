module

public import MandelbrotArea.BackwardGrowth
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
# An explicit minimum duration for short trips from one small disk back to itself
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

variable {H : ℝ} {T : ℕ}

public lemma gap_size (b : 4 ≤ H) (a : 0 < r)
    (p : 2*H^T*r ≤ 1) (l : n+1 < T) : H^n*(20*r^2) ≤ 5*r/8 := by
  have h : 1 ≤ H := by linarith
  have y := one_pos.trans_le h
  have u : 16*H^n ≤ H^T := by
    apply le_trans _ (pow_le_pow_right₀ h (by omega : n+2 ≤ T))
    rw [pow_add,mul_comm (16:ℝ)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have e : 32*H^n*r ≤ 1 := by
    linarith only [p,mul_le_mul_of_nonneg_right u a.le]
  linarith only [mul_le_mul_of_nonneg_right e a.le]

public lemma return_map (b : 4 ≤ H) (k : ‖c‖ ≤ (H/2)^2-H/2)
    (a : 0 < r) (u : r ≤ 1/2) (p : H^n*(20*r^2) ≤ 5*r/8)
    (x' : ‖x‖ ≤ 2*r) (y : ‖(quad c)^[n+1] x‖ ≤ 2*r) :
    MapsTo ((quad c)^[n+1]) (ball 0 (4*r)) (closedBall 0 (3*r)) := by
  intro z hz
  have d : dist (quad c z) (quad c x) ≤ 20*r^2 := by
    rw [dist_eq_norm,quad,quad,add_sub_add_right_eq_sub]
    have m := norm_sub_le (z^2) (x^2)
    rw [norm_pow,norm_pow] at m
    linarith only [m,pow_le_pow_left₀ (norm_nonneg _) x' 2,
      pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le 2]
  rw [iterate_succ_apply] at y
  have e := growth b k (n := n) (by exact y.trans (by linarith : 2*r ≤ H/2))
    (by positivity : 0 ≤ 20*r^2) (by linarith) d
  have t : dist ((quad c)^[n] (quad c z)) ((quad c)^[n] (quad c x)) ≤ r := by
    refine e.trans ?_
    have h : 0 < H := by linarith
    linarith only [p,mul_le_mul_of_nonneg_left (show 1+H^n*(20*r^2) ≤ 3/2 by linarith)
      (show 0 ≤ H^n*(20*r^2) by positivity),a]
  rw [mem_closedBall,iterate_succ_apply]
  have q := dist_triangle ((quad c)^[n] (quad c z)) ((quad c)^[n] (quad c x)) 0
  rw [dist_zero_right ((quad c)^[n] (quad c x))] at q
  linarith only [q,y,t]

public lemma return_trap (b : 4 ≤ H) (k : ‖c‖ ≤ (H/2)^2-H/2)
    (a : 0 < r) (u : r ≤ 1/2) (p : H^n*(20*r^2) ≤ 5*r/8)
    (x' : ‖x‖ ≤ 2*r) (y : ‖(quad c)^[n+1] x‖ ≤ 2*r) : c ∈ test (n+1) := by
  refine disk_attracts (z := 0) (r := 3*r) (R := 4*r) (by positivity) (by linarith) ?_
  exact return_map b k a u p x' y

public theorem quiet (s : NoShort c n) (b : 4 ≤ H) (k : ‖c‖ ≤ (H/2)^2-H/2)
    (a : 0 < r) (p : 2*H^T*r ≤ 1) : Quiet c n T r := by
  intro x x' j d l y
  by_contra! v
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.ne'
  have u : r ≤ 1/2 := by
    linarith only [p,mul_le_mul_of_nonneg_right
      (one_le_pow₀ (n := T) (by linarith : 1 ≤ H)) a.le]
  exact s _ l (return_trap b k a u (gap_size b a p v) x' y)

end
end MandelbrotArea.Periods.Backward
