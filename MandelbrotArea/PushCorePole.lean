module

public import MandelbrotArea.PushPeak
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The principal pole dominates in a disk without later orbit points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

public lemma away (u : clearance c n B) (p : 0 < B) (l : i+1 < n) :
    B^2 ≤ dist (critical (i+1) c) c := by
  rw [dist_eq_norm]
  change B^2 ≤ ‖critical i c ^ 2 + c - c‖
  rw [add_sub_cancel_right,norm_pow]
  exact pow_le_pow_left₀ p.le (u i (by omega)) 2

public lemma tail_atom (w : 0 < r) (v : z ∈ ball c r)
    (u : 1 ≤ A) (e : 4*r*A ≤ dist y c) (a : ℂ) :
    2*r*A * ‖a/(z-y)‖ ≤ ‖a‖ := by
  have d : 2*r*A ≤ ‖z-y‖ := by
    rw [← dist_eq_norm]
    linarith only [e,dist_triangle y z c,mem_ball.mp v,dist_comm y z,w,
      mul_le_mul_of_nonneg_left u w.le]
  have j : 0 < ‖z-y‖ := lt_of_lt_of_le (by have := zero_lt_one.trans_le u;positivity) d
  rw [norm_div,← mul_div_assoc,div_le_iff₀ j,mul_comm ‖a‖]
  exact mul_le_mul_of_nonneg_right d (norm_nonneg _)

public theorem pole_dominates (l : 0 < n) (u : clearance c n B) (p : 0 < B)
    (w : 0 < r) (e : 4*r*weights c n ≤ B^2) (v : z ∈ ball c r) (a : z ≠ c) :
    1 ≤ 2*r * ‖poles n (fun i ↦ critical i c) (invDyn c) z‖ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  let A := weights c (m+1)
  have g : 1 ≤ A := weights_one _ _
  have b := zero_lt_one.trans_le g
  let f (i : ℕ) := invDyn c (i+1)/(z-critical (i+1) c)
  have t : 2*r*A * ‖∑ i ∈ Finset.range m, f i‖ ≤ A := by
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ 2*r*A)).trans
    have k : A = total (m+1) (invDyn c) := (total_eq _ _).symm
    rw [Finset.mul_sum]
    refine le_trans ?_ k.ge
    rw [total,Finset.sum_range_succ,Finset.sum_range_succ']
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact Finset.sum_le_sum fun i m ↦ tail_atom w v g
      (e.trans (away u p (Nat.succ_lt_succ (Finset.mem_range.mp m)))) _
  have j : 2*r * ‖∑ i ∈ Finset.range m, f i‖ ≤ 1 :=
    le_of_mul_le_mul_right (by rw [one_mul,mul_right_comm];exact t) b
  let x : ℂ := 1/(z-c)
  have h : 1 ≤ r*‖x‖ := by
    rw [show x = _ from rfl,norm_div,norm_one,← mul_div_assoc,mul_one,
      one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr a)),← dist_eq_norm]
    exact (mem_ball.mp v).le
  have d : poles (m+1) (fun i ↦ critical i c) (invDyn c) z = (∑ i ∈ Finset.range m, f i)+x := by
    rw [poles,Finset.sum_range_succ',show invDyn c 0 = 1 by simp [invDyn,dyn,orbit]]
    rfl
  rw [d]
  have o := norm_sub_le ((∑ i ∈ Finset.range m, f i)+x) (∑ i ∈ Finset.range m, f i)
  rw [add_sub_cancel_left] at o
  linarith only [h,j,mul_le_mul_of_nonneg_left o w.le]

end
end MandelbrotArea.Periods.Pushforward
