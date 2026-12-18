module

public import MandelbrotArea.RescaleBranch
public import MandelbrotArea.DiskAttraction
public import MandelbrotArea.PhysicalGrowth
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
# Derivative gain from a central inverse and the absence of attraction
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Branch

variable (h : Branch c n q B d)
include h

public lemma offset : B*‖critical q c‖ ≤ 2*d*‖dyn c q‖ := by
  obtain ⟨y,e,m⟩ := h.zero
  have a := h.large
  have s := h.positive
  have v : 8*dist y c < B*d := by
    linarith only [m,mul_le_mul_of_nonneg_right a (dist_nonneg (x:=y) (y:=c)),
      mul_le_mul_of_nonneg_right a s.le,s]
  have u := (physical_growth ((iterate_entire c q).mono (subset_univ _)) h.univalent v).1
  rw [e,dist_zero_left,← critical_eq,(state c c q).2.deriv] at u
  change _ ≤ _ * ‖dyn c q‖ at u
  linarith only [mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ B),
    mul_le_mul_of_nonneg_right m.le (norm_nonneg (dyn c q))]

public lemma variation {x : ℂ} (u : dist x c = d) :
    ‖dyn c q‖ ≤ 2*‖deriv ((quad c)^[q]) x‖ := by
  have a : ball x (16*d) ⊆ ball c (B*d) := ball_subset_ball' (by
    linarith only [h.positive,u,mul_le_mul_of_nonneg_right h.large h.positive.le])
  have y := (physical_growth ((iterate_entire c q).mono (subset_univ _))
    (h.univalent.mono a) (show 8*dist c x < 16*d by rw [dist_comm,u]; linarith [h.positive])).2
  rw [(state c c q).2.deriv] at y
  exact y

/-- A preimage much closer than the reciprocal square derivative
would give an attracting periodic point. -/
public theorem gain (s : NoShort c n) :
    B < 16*d*‖dyn c q‖^2 := by
  obtain ⟨y,e,m⟩ := h.zero
  have l : 0 < dist y c := dist_pos.mpr fun k ↦ by
    subst y
    have g := (s.weaken (show q+1 ≤ n from h.short)).nonzero
    rw [dyn_succ,critical_eq,e] at g
    simp at g
  let r := √(dist y c)
  have p : 0 < r := Real.sqrt_pos.mpr l
  have r2 : r^2 = dist y c := Real.sq_sqrt l.le
  have b : 8*dist y c < B*d := by
    linarith only [m,mul_le_mul_of_nonneg_right h.large l.le,
      mul_le_mul_of_nonneg_right h.large h.positive.le,l]
  have t : ∀ z, dist z c ≤ dist y c →
      dist ((quad c)^[q] z) ((quad c)^[q] c) ≤ 2*dist y c*‖dyn c q‖ := by
    intro z g
    have u := (physical_growth ((iterate_entire c q).mono (subset_univ _)) h.univalent
      (show 8*dist z c < B*d by linarith)).1
    rw [(state c c q).2.deriv] at u
    exact u.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have v : 1 ≤ 4*r*‖dyn c q‖ := by
    by_contra! w
    have k : 0 < 4*dist y c * ‖dyn c q‖ := by
      have := norm_pos_iff.mpr (s.weaken h.short.le).nonzero
      positivity
    have u : 4*dist y c * ‖dyn c q‖ < r := by
      rw [← r2]
      linarith only [mul_lt_mul_of_pos_left w p]
    apply s (q+1) h.short (disk_attracts (z:=0) k u ?_)
    intro z a
    have m' : dist (quad c z) c ≤ dist y c := by
      rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow,← r2]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp a).le _
    rw [mem_closedBall,iterate_succ_apply,← e]
    exact (dist_triangle_right _ _ ((quad c)^[q] c)).trans (by
      linarith only [t _ m',t y le_rfl])
  have k := one_le_pow₀ v (n:=2)
  rw [mul_pow,mul_pow,r2] at k
  have a := mul_le_mul_of_nonneg_left k (by linarith only [h.large] : 0 ≤ B)
  have y' := norm_pos_iff.mpr (s.weaken h.short.le).nonzero
  linarith only [a,mul_lt_mul_of_pos_right m (sq_pos_of_pos y')]

end Branch

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
