module

public import MandelbrotArea.LocalCubicRateSegment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# The nearest earlier iterate and the first visit in the gap
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

/-- The prefix contains no return to the larger disk at the critical value. -/
@[expose] public def Prefix (c : ℂ) (m : ℕ) (R : ℝ) : Prop :=
  ∀ i : ℕ, 0 < i → i < m → 256*R ≤ dist (critical i c) c

public lemma Prefix.time (h : Prefix c m R) (u : 0 < i)
    (d : dist (critical i c) c < 256*R) : m ≤ i :=
  le_of_not_gt fun w ↦ d.not_ge (h i u w)

namespace Rate
variable {θ : ℝ}

public lemma neighbors (s : Safe c n θ) (v : Near c n n k) :
    speed c θ k ≤ 8*speed c θ n ∧
    dist (critical k c) c ≤ 2*dist (critical n c) c ∧
    dist (critical k c) (critical n c) ≤ 8*speed c θ n*dist (critical n c) c := by
  have l := v.1
  have a := Nat.zero_lt_of_lt l
  have r := v.2 0 a
  rw [show critical 0 c = c by rfl,dist_comm c] at r
  have g : dist (critical k c) c ≤ 2*dist (critical n c) c := by
    linarith only [dist_triangle (critical k c) (critical n c) c,r]
  rcases (dist_nonneg (x:=critical k c) (y:=critical n c)).eq_or_lt with e|e
  · rw [← e]
    exact ⟨by linarith only [equal_segment s l (dist_eq_zero.mp e.symm),s.speed_pos.le],
      g,mul_nonneg (mul_nonneg (by norm_num) s.speed_pos.le) dist_nonneg⟩
  refine ⟨?_,g,?_⟩
  · have J := segment_bound s l e (fun j w ↦ v.2 _ (by omega)) one_pos le_rfl
    apply le_of_mul_le_mul_left _ e
    linarith only [J]
  have K := segment_bound s a e (fun j w ↦ v.2 _ (by omega)) one_pos le_rfl
  rw [speed_zero,show critical 0 c = c by rfl,
    dist_comm c (critical n c)] at K
  linarith only [K,mul_le_mul_of_nonneg_right r (s.speed_pos.le)]

public lemma gap (s : Safe c n θ) (u : k < n)
    (a : dist (critical k c) c ≤ 2*dist (critical n c) c)
    (b : speed c θ n ≤ 2*speed c θ k) :
    ∃ j, 0 < j ∧ j ≤ n-k ∧ dist (critical j c) c ≤ 100*dist (critical n c) c := by
  replace b := compare_speed s u.le (by norm_num) b
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt u).ne'
  have t := norm_pos_iff.mpr s.nonzero
  rw [Rescaling.critical_step] at t b
  have r : 0 < ‖critical n c‖ := by
    by_contra! e
    rw [le_antisymm e (norm_nonneg _),mul_zero,zero_mul] at t
    exact lt_irrefl _ t
  let F := ‖deriv ((quad c)^[n-k]) (critical k c)‖
  have l : k ≤ n := by omega
  have G : ‖dyn c n‖ = F*‖dyn c k‖ := by
    unfold F;rw [← norm_mul,← dyn_add,Nat.sub_add_cancel l]
  rw [G] at b
  have Q : ‖critical n c‖*F ≤ 1 := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (s.weaken u.le).nonzero)
    linarith only [b]
  rw [Gap.square_distance] at a
  have W : 4*dist (critical k c) c*F < 9*‖critical n c‖ := by
    linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ F from norm_nonneg _),
      mul_le_mul_of_nonneg_left Q r.le,r]
  obtain ⟨i,j,d⟩ := Rescaling.terminal_near (by positivity : 0 < 9*‖critical n c‖)
    (show (quad c)^[n-k] (critical k c) = critical n c by
      rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l,← critical_eq]) W
  refine ⟨i+1,by omega,by omega,?_⟩
  have m := dist_triangle (critical i c) (critical n c) 0
  rw [dist_zero_right,dist_zero_right] at m
  rw [Gap.square_distance,Gap.square_distance]
  linarith only [pow_le_pow_left₀ (norm_nonneg (critical i c))
    (show ‖critical i c‖ ≤ 10*‖critical n c‖ by linarith only [m,d]) 2]

end Rate

public lemma neighbors (s : NoShort c n) (v : Near c n n k) :
    ‖dyn c k‖ ≤ 8*‖dyn c n‖ ∧
    dist (critical k c) c ≤ 2*dist (critical n c) c ∧
    dist (critical k c) (critical n c) ≤ 8*‖dyn c n‖*dist (critical n c) c := by
  simpa only [Rate.speed_one] using Rate.neighbors (Rate.safe_one s) v

public lemma gap (s : NoShort c n) (u : k < n)
    (a : dist (critical k c) c ≤ 2*dist (critical n c) c)
    (b : ‖dyn c n‖ ≤ 2*‖dyn c k‖) :
    ∃ j, 0 < j ∧ j ≤ n-k ∧ dist (critical j c) c ≤ 100*dist (critical n c) c := by
  exact Rate.gap (Rate.safe_one s) u a (by simpa only [Rate.speed_one] using b)

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
