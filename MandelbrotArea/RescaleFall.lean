module

public import MandelbrotArea.RescaleObstruction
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
# The terminal value is forced below the first minimum
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace TwoMinima
variable (h : TwoMinima c n K i j l)
include h

public lemma jump_pay (s : c ∉ attracting) (k : 1 ≤ K) (a : 1 ≤ A)
    (v : Low c A (n+1)) (u : m ≤ l)
    (t : K^2*‖dyn c m‖*‖dyn c (i+1)‖ < 192*‖dyn c n‖) :
    K^2*‖critical n c‖ < 768*A*‖critical m c‖ := by
  have e := h.index
  have z := h.step.lt
  have b := (v (i+1+m+1) (by omega)).trans
    (mul_le_mul_of_nonneg_left (h.copied s k u) (zero_le_one.trans a))
  rw [critical_step c n,critical_step c m] at b
  have g := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have y : NoShort c (i+1) := fun _ _ f ↦ s (mem_iUnion.mpr ⟨_,f⟩)
  have p : NoShort c m := fun _ _ f ↦ s (mem_iUnion.mpr ⟨_,f⟩)
  apply lt_of_mul_lt_mul_right _ (norm_pos_iff.mpr p.nonzero).le
  apply lt_of_mul_lt_mul_right _ (norm_pos_iff.mpr y.nonzero).le
  linarith only [b,mul_lt_mul_of_pos_right t g]

public theorem deep (s : c ∉ attracting) (k : 1 ≤ K) (a : 1 ≤ A) (b : 1536*A ≤ K^2)
    (v : Low c A (n+1)) : K*‖critical n c‖ < A*‖critical i c‖ := by
  obtain ⟨m,u,r,w,t,e⟩ := h.target s k
  have y : NoShort c (i+1) := fun _ _ f ↦ s (mem_iUnion.mpr ⟨_,f⟩)
  have j' := norm_pos_iff.mpr y.nonzero
  have p := norm_pos_iff.mpr (LocalSize.no_zero s i)
  have z := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have t' : K^2*‖dyn c m‖*‖dyn c (i+1)‖ < 192*‖dyn c n‖ := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg ‖critical i c‖)
    linarith only [e,mul_lt_mul_of_pos_right t j']
  have o := h.jump_pay s k a v u t'
  have l : 2*‖critical n c‖ < ‖critical m c‖ := by
    apply lt_of_mul_lt_mul_left _ (zero_le_one.trans a)
    linarith only [o,mul_le_mul_of_nonneg_right b z.le]
  have q := (h.step.cleared (K:=K) le_rfl).before s k (u.trans_lt h.shorter)
  have d := dist_triangle (critical m c) (critical n c) 0
  rw [dist_zero_right,dist_zero_right] at d
  have f : 16*K*‖critical i c‖ < r := by linarith only [d,q,l,w]
  have r' := v (i+1) (Nat.succ_le_succ (h.step.lt.trans h.step.stop).le)
  rw [critical_step c n] at r'
  apply lt_of_mul_lt_mul_right _ j'.le
  apply lt_of_mul_lt_mul_right _ p.le
  linarith only [mul_lt_mul_of_pos_right f (mul_pos j' z),
    mul_le_mul_of_nonneg_right e z.le,
    mul_le_mul_of_nonneg_right r' (sq_nonneg ‖critical i c‖),
    mul_nonneg (mul_nonneg (zero_le_one.trans a) j'.le) (sq_nonneg ‖critical i c‖)]

end TwoMinima

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
