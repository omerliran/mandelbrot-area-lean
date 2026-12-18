module

public import MandelbrotArea.LocalCubicRateSpeed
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
# A comparison valid in the presence of weakly attracting cycles
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Rate
variable {θ : ℝ} {g : ℂ → ℂ}

public lemma radius_le (s : Safe c q θ) (h : Pullback c z q R g)
    (p : 0 < b) (l : b ≤ 1) :
    b * θ^q * ‖deriv g 0‖ ≤ (1+b)^2 * (dist (g 0) z + b*R) := by
  let A := b/(1+b)^2 * ‖deriv g 0‖ - dist (g 0) z
  have u := h.pos
  have v : MapsTo ((quad c)^[q]) (ball z A) (closedBall z (b*R)) := by
    intro w hw
    have y : w ∈ ball (g 0) (b/(1+b)^2 * ‖deriv g 0‖) := by
      change dist w z < b/(1+b)^2 * ‖deriv g 0‖ - dist (g 0) z at hw
      exact mem_ball.mpr (by linarith only [hw,dist_triangle_right w (g 0) z])
    rcases l.eq_or_lt with rfl|r
    · rw [show (1:ℝ)/(1+1)^2 * ‖deriv g 0‖ = ‖deriv g 0‖/4 by ring] at y
      obtain ⟨x,m,rfl⟩ := koebe_quarter h.ana h.inj y
      rw [h.solves _ m,mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,
        Complex.norm_real,Real.norm_of_nonneg u.le,one_mul]
      exact (mul_lt_of_lt_one_right u (mem_ball_zero_iff.mp m)).le
    obtain ⟨x,m,rfl⟩ := Univalent.round_image h.ana h.inj p.le r y
    rw [h.solves _ (closedBall_subset_ball r m),mem_closedBall,dist_eq_norm,
      add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg u.le,mul_comm]
    exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp m) u.le
  have f := s.disk le_rfl (mul_pos p u) v
  have t := mul_le_of_le_one_left (dist_nonneg (x:=g 0) (y:=z))
    (pow_le_one₀ s.pos.le s.one (n:=q))
  unfold A at f
  have a : θ^q * (b/(1+b)^2 * ‖deriv g 0‖) ≤ dist (g 0) z + b*R := by
    linarith only [t,f]
  field_simp at a
  linarith only [a]

public lemma segment_bound (s : Safe c n θ) (l : i < n)
    (p : 0 < R) (v : ∀ k < n-i, R ≤ dist (critical k c) (critical n c))
    (t : 0 < b) (a : b ≤ 1) :
    b * R * speed c θ i ≤
      (1+b)^2 * (dist (critical i c) (critical n c) + b*R) * speed c θ n := by
  have e : (quad c)^[n-i] (critical i c) = critical n c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l.le,← critical_eq]
  obtain ⟨g,h,w⟩ := land p e v
  have f := radius_le (s.weaken (Nat.sub_le _ _)) h t a
  have j := h.slope Charts.center_mem
  rw [w] at f j
  rw [← mul_le_mul_iff_left₀ (pow_pos s.pos n),mul_assoc _ (speed _ _ n),speed_mul s,
    show θ^n = θ^(n-i)*θ^i by rw [← pow_add,Nat.sub_add_cancel l.le],
    ← mul_assoc,mul_right_comm (_ * _) (θ^(n-i)) (θ^i),mul_assoc _ (speed _ _ i),
    speed_mul (s.weaken l.le),chain_rule l.le,norm_mul,← mul_assoc _ _ ‖dyn c i‖,
    mul_right_comm _ ‖dyn c i‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right f (norm_nonneg _))
  rw [mul_assoc _ ‖deriv g 0‖,mul_comm ‖deriv g 0‖,j]
  exact le_of_eq (by ring)

end Rate

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
