module

public import MandelbrotArea.RescaleBoundaryMax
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# Fixed derivative control from a variable lower estimate
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

namespace Normalized
variable (h : Normalized f c A)
include h

public lemma high : A ≤ -Real.log ‖deriv f c‖ := by
  have u := Real.log_le_log (h.pos h.center) h.initial
  rw [Real.log_exp] at u
  linarith only [u]

public lemma cap (v : z ∈ small f c) :
    -Real.log ‖deriv f z‖ - ‖f z‖^2 ≤ 5*A+1 := by
  have t : 0 < 1+‖f z‖ := by positivity
  have e := Real.log_le_log (Real.exp_pos _) (h.product z v.1)
  rw [Real.log_exp,Real.log_mul (h.pos v).ne' t.ne'] at e
  linarith only [e,Real.log_le_sub_one_of_pos t,sq_nonneg (‖f z‖-1/2)]

/-- A single small derivative, together with the global product
estimate on the unit disk, controls the derivative on a fixed subdisk. -/
public theorem slope (v : dist x c ≤ step) : ‖deriv f x‖ < 2 := by
  by_contra! t
  obtain ⟨g,n,d⟩ := obstacle h.ana h.center step_pos v t
  obtain ⟨z,i,b,w⟩ := h.max d (A/(64*n))
  have a : 0 < A := by linarith only [h.large]
  have e := pow_le_pow_left₀ (norm_nonneg _) h.value 2
  have q := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp i.1) 2
  simp only [score,dist_self] at b
  rcases w with y|y
  · have u := weigh a d.count (d.far h.center i y)
    linarith only [b,q,e,h.high,h.cap i,u,h.large]
  rw [y,Real.log_one] at b
  have u := weigh a d.count (d.near h.center i)
  linarith only [b,q,e,h.high,u,h.large,sq_nonneg ‖f z‖]

end Normalized

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
