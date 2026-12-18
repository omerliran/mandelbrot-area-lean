module

public import MandelbrotArea.RescaleOrdered
public import MandelbrotArea.RescaleClearance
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
# One block of the terminal return on the disk of its distinguished zero
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Two
variable (h : Two c w n B i j l)
include h

public lemma radius_pos : 0 < sqsize c w j :=
  h.step.scale.positive.trans (h.step.increase h.size)

public lemma disk : InjOn ((quad c)^[l]) (ball c (2*B^2 * sqsize c w j)) := by
  rw [show 2*B^2*sqsize c w j = B*(2*B*sqsize c w j) by ring]
  exact h.tail.univalent

public lemma first (p : m < l) (e : dist x c < 2*B^2 * sqsize c w j) :
    (quad c)^[m] x ≠ 0 := by
  apply h.tail.early_free p
  rw [mem_ball,show B*(2*B*sqsize c w j) = 2*B^2*sqsize c w j by ring]
  exact e

public lemma comparison :
    ‖critical l c‖ ≤ 2*sqsize c w j*‖dyn c l‖ ∧
    sqsize c w j*‖dyn c l‖ ≤ 4*‖critical l c‖ := by
  obtain ⟨z,r⟩ := terminal_zero h.root h.index
  constructor
  · have v := (physical_growth ((iterate_entire c l).mono (subset_univ _)) h.disk
      (z := (quad c)^[j+1] w) (by
        linarith only [r,h.radius_pos,mul_le_mul_of_nonneg_right h.size h.radius_pos.le])).1
    rw [z,dist_zero_left,← critical_eq,r,(state c c l).2.deriv] at v
    exact v
  apply h.tail.radius_bound (z:=(quad c)^[j] w)
  · rw [← iterate_add_apply,show l+1+j = n by have := h.index; omega,h.root]
  change B*sqsize c w j < _
  linarith only [mul_pos (by linarith only [h.big] : 0 < B) h.radius_pos]

public lemma squared (a : ‖dyn c (l+1)‖ ≤ A) :
    ‖critical l c‖^2 ≤ A * sqsize c w j := by
  rw [critical_step] at a
  linarith only [mul_le_mul_of_nonneg_right a h.radius_pos.le,
    mul_le_mul_of_nonneg_right h.comparison.1 (norm_nonneg (critical l c))]

public lemma control (u : 1 ≤ R) (v : 8*R < 2*B^2) (t : dist x c ≤ R * sqsize c w j) :
    ‖(quad c)^[l] x‖ ≤ 9*R*‖critical l c‖ := by
  have z := (physical_growth ((iterate_entire c l).mono (subset_univ _)) h.disk
    (z:=x) (by linarith only [t,mul_lt_mul_of_pos_right v h.radius_pos])).1
  rw [← critical_eq,(state c c l).2.deriv] at z
  have m : dist ((quad c)^[l] x) (critical l c) ≤ 2*dist x c*‖dyn c l‖ := z
  have T := dist_triangle ((quad c)^[l] x) (critical l c) 0
  rw [dist_zero_right,dist_zero_right] at T
  linarith only [m,T,
    mul_le_mul_of_nonneg_left h.comparison.2 (zero_le_one.trans u),
    mul_le_mul_of_nonneg_right t (norm_nonneg (dyn c l)),
    mul_le_mul_of_nonneg_right u (norm_nonneg (critical l c))]

public lemma block (a : ‖dyn c (l+1)‖ ≤ A)
    (u : 1 ≤ R) (v : 8*R < 2*B^2) (t : dist x c ≤ R * sqsize c w j) :
    dist ((quad c)^[l+1] x) c ≤ 81*A*R^2 * sqsize c w j := by
  rw [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) (h.control u v t) 2).trans
  linarith only [mul_le_mul_of_nonneg_left (h.squared a) (sq_nonneg R)]

end Two

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
