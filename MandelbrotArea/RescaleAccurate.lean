module

public import MandelbrotArea.RescaleContactPath
public import MandelbrotArea.RescaleFree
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
# Precision of a pullback to the nearest root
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

open Complex (exp)
open Schottky Contacts
variable {Y Z W F G : ℂ → ℂ} {D H M η σ : ℝ}

open Contraction.Carve.Clearance

/-- Improving the accuracy of an approximate hit costs only the
relative terminal error. The estimate is linear in the initial distance. -/
public lemma accurate_zero (p : 0 < r)
    (z : (quad c)^[i] x = y) (b : ‖y‖ < r)
    (h : ∀ m ≤ i, 32*r ≤ ‖critical m c‖) :
    ∃ u, (quad c)^[i] u = 0 ∧ r * dist u x ≤ ‖y‖ * dist x c := by
  have t : ∀ m ≤ i, 16*r ≤ dist (critical m c) y := by
    intro m e
    have d := dist_triangle (critical m c) y 0
    rw [dist_zero_right,dist_zero_right] at d
    linarith only [p,h m e,b,d]
  obtain ⟨g,l,o⟩ := land (by positivity : 0 < 16*r) z (fun m e ↦ t m e.le)
  have j : ‖deriv g 0‖ ≤ 4*dist x c := by
    by_contra! k
    have w : c ∈ ball (g 0) (‖deriv g 0‖/4) := by
      rw [mem_ball,o,dist_comm]
      linarith only [k]
    obtain ⟨v,m,e⟩ := koebe_quarter l.ana l.inj w
    have d := t i le_rfl
    have f := l.solves v m
    rw [e,← critical_eq] at f
    rw [f,dist_eq_norm,add_sub_cancel_left,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (by positivity)] at d
    exact d.not_gt (mul_lt_of_lt_one_right (by positivity) (mem_ball_zero_iff.mp m))
  let v := -y/((16*r:ℝ):ℂ)
  have f : 8*dist v 0 < 1 := by
    unfold v
    rw [dist_zero_right,norm_div,norm_neg,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [p,b]
  have e : v ∈ disk := mem_ball.mpr (by linarith only [f])
  refine ⟨g v,?_,?_⟩
  · rw [l.solves v e]
    unfold v
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity)),add_neg_cancel]
  have d := (physical_growth l.ana l.inj f).1
  rw [o] at d
  have l : 16*r*dist v 0 = ‖y‖ := by
    unfold v
    rw [dist_zero_right,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_div_cancel₀ _ (by positivity)
  apply (mul_le_mul_of_nonneg_left d p.le).trans
  linarith only [mul_le_mul_of_nonneg_left j
    (show 0 ≤ 2*r*dist v 0 by positivity),congrArg (· * dist x c) l,
    mul_nonneg (norm_nonneg y) (dist_nonneg (x:=x) (y:=c))]

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
