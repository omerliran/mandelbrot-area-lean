module

public import MandelbrotArea.LocalCubicRatePick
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
# Normalizing derivative growth by the least periodic rate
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

public lemma Safe.avoids (s : Safe c (n+1) θ) : critical n c ≠ 0 := by
  intro e
  have h := s.fixed _ le_rfl 0 ((zero_start c n).trans e)
  have z : mulAt c 0 (n+1) = 0 := (orbit_from_zero c n).2
  rw [z,norm_zero] at h
  exact h.not_gt (pow_pos s.pos _)

public lemma Safe.nonzero (s : Safe c n θ) : dyn c n ≠ 0 := by
  induction n with
  | zero => simp [dyn,orbit]
  | succ n ih =>
    rw [dyn_succ]
    exact mul_ne_zero (mul_ne_zero two_ne_zero s.avoids) (ih (s.weaken (Nat.le_succ _)))

@[expose] public def speed (c : ℂ) (θ : ℝ) (n : ℕ) : ℝ := ‖dyn c n‖ / θ^n

public lemma speed_zero : speed c θ 0 = 1 := by simp [speed,dyn,orbit]

public lemma speed_one : speed c 1 n = ‖dyn c n‖ := by simp [speed]

public lemma speed_nonneg (p : 0 < θ) : 0 ≤ speed c θ n :=
  div_nonneg (norm_nonneg _) (pow_nonneg p.le _)

public lemma Safe.speed_pos (s : Safe c n θ) : 0 < speed c θ n :=
  div_pos (norm_pos_iff.mpr s.nonzero) (pow_pos s.pos _)

public lemma speed_mul (s : Safe c n θ) : speed c θ n * θ^n = ‖dyn c n‖ :=
  div_mul_cancel₀ _ (pow_pos s.pos _).ne'

public lemma compare_speed (s : Safe c n θ) (l : i ≤ n) (a : 0 ≤ A)
    (t : speed c θ n ≤ A * speed c θ i) : ‖dyn c n‖ ≤ A * ‖dyn c i‖ := by
  rw [← speed_mul s,← speed_mul (s.weaken l),← mul_assoc]
  exact mul_le_mul t (pow_le_pow_of_le_one s.pos.le s.one l)
    (pow_pos s.pos _).le (mul_nonneg a (s.weaken l).speed_pos.le)

public lemma equal_segment (s : Safe c n θ) (l : i < n)
    (e : critical i c = critical n c) : speed c θ i ≤ speed c θ n := by
  have h : (quad c)^[n-i] (critical i c) = critical i c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l.le,← critical_eq,← critical_eq]
    exact e.symm
  have b := s.fixed _ (Nat.sub_le _ _) _ h
  rw [← mul_le_mul_iff_left₀ (pow_pos s.pos n),speed_mul s,chain_rule l.le,norm_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  rw [show θ^n = θ^(n-i)*θ^i by rw [← pow_add,Nat.sub_add_cancel l.le],
    mul_left_comm,speed_mul (s.weaken l.le)]

end Rate

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
