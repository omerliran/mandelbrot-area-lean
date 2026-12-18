module

public import MandelbrotArea.SurgeryCore
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A small derivative forces an earlier value relatively close to the same return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Terminal

variable {K T W D : Set ℂ} {q : ℕ} {η : ℝ}


open Visits

public lemma double_norm (x : ℂ) (n : ℕ) :
    ‖dyn x (n+1)‖ = 2*‖critical n x‖*‖dyn x n‖ := by
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]

public lemma echo (v : NoShort x (n+1)) (d : ‖dyn x (n+1)‖ ≤ 1/32) :
    ∃ i < n, dist (critical i x) (critical n x) <
      8 * ‖dyn x (n+1)‖ * ‖critical n x‖ := by
  by_contra! h
  have p := norm_pos_iff.mpr v.nonzero
  have u := norm_pos_iff.mpr (v.weaken (Nat.le_succ n)).nonzero
  have l := norm_pos_iff.mpr (orbit_nonzero v.nonzero (Nat.lt_succ_self n))
  let R := 8 * ‖dyn x (n+1)‖ * ‖critical n x‖
  have k : 0 < R := by unfold R; positivity
  obtain ⟨g,a,t⟩ := land k (critical_eq n x).symm h
  have b := a.slope Charts.center_mem
  rw [t] at b
  change ‖dyn x n‖ * ‖deriv g 0‖ = R at b
  have r : ‖deriv g 0‖ = 16*‖critical n x‖^2 := by
    apply mul_left_cancel₀ u.ne'
    rw [b]
    unfold R
    rw [double_norm]
    ring
  apply v _ le_rfl (disk_attracts (z:=critical n x) k (show R < 2*R by linarith) ?_)
  intro z m
  have q : ‖z‖ < 2*‖critical n x‖ := by
    have t := norm_le_norm_sub_add z (critical n x)
    rw [← dist_eq_norm] at t
    have w : 2*R ≤ ‖critical n x‖ := by
      unfold R
      linarith only [mul_le_mul_of_nonneg_right d l.le,l]
    linarith only [t,w,mem_ball.mp m]
  have j : quad x z ∈ ball (g 0) (‖deriv g 0‖/4) := by
    rw [mem_ball,t,dist_eq_norm,quad,add_sub_cancel_right,norm_pow,r]
    nlinarith only [pow_lt_pow_left₀ q (norm_nonneg _) (by decide : 2 ≠ 0)]
  obtain ⟨y,e,i⟩ := koebe_quarter a.ana a.inj j
  rw [iterate_succ_apply,← i,a.solves y e,mem_closedBall,dist_eq_norm,add_sub_cancel_left,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg k.le]
  exact (mul_lt_of_lt_one_right k (mem_ball_zero_iff.mp e)).le

public lemma echo_nearest (v : NoShort x (n+1)) (d : ‖dyn x (n+1)‖ ≤ 1/32) :
    ∃ i < n, dist (critical i x) (critical n x) <
      8 * ‖dyn x (n+1)‖ * ‖critical n x‖ ∧
      ‖dyn x (i+1)‖ ≤ 10 * ‖dyn x (n+1)‖ := by
  obtain ⟨j,m,y⟩ := echo v d
  obtain ⟨i,g⟩ := nearest x n (show 0 < n by omega)
  have t := (g.2 j m).trans_lt y
  have b : ‖dyn x i‖ ≤ 8 * ‖dyn x n‖ := by
    have h := v.weaken (Nat.le_succ n)
    by_cases e : critical i x = critical n x
    · exact (equal_segment h g.1 e).trans
        (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
    have k := dist_pos.mpr e
    have w := segment_bound h g.1 k (fun j l ↦ g.2 j (by omega)) one_pos le_rfl
    apply le_of_mul_le_mul_left _ k
    linarith only [w]
  have r := norm_le_norm_sub_add (critical i x) (critical n x)
  rw [← dist_eq_norm] at r
  have p : ‖critical i x‖ ≤ (5/4)*‖critical n x‖ := by
    linarith only [t,r,mul_le_mul_of_nonneg_right d (norm_nonneg (critical n x))]
  refine ⟨i,g.1,t,?_⟩
  rw [double_norm,double_norm]
  linarith only [mul_le_mul p b (norm_nonneg _) (by positivity)]

end Terminal

end
end MandelbrotArea.Periods.Surgery
