module

public import MandelbrotArea.RescaleSignedBudget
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
# Comparing an actual preimage derivative with a single critical derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

open ReturnJet.Reciprocal
namespace Signed
open ReturnJet.Reciprocal renaming coeff → weightAt, moment → signedMoment
variable {ξ ν μ : ℂ} {C : ℝ}

/-- A preimage of depth at least one cannot be zero itself. -/
public lemma nonzero (s : c ∉ attracting) (e : (quad c)^[j+1] z = 0) : z ≠ 0 := by
  intro v
  rw [v,iterate_succ_apply,show quad c 0 = c by simp [quad]] at e
  exact LocalSize.no_zero s j ((critical_eq j c).trans e)

public lemma square_reciprocal (s : c ∉ attracting) (e : (quad c)^[j+1] z = 0)
    (h : 4*T*‖z‖^2 ≤ 1) :
    ∃ ξ : ℂ, ξ*z^2 = 1 ∧ 4*T ≤ ‖ξ‖ := by
  have v := nonzero s e
  have r := inv_mul_cancel₀ (pow_ne_zero 2 v)
  refine ⟨_,r,le_of_mul_le_mul_right ?_ (sq_pos_of_pos (norm_pos_iff.mpr v))⟩
  rwa [reciprocal_norm r]

namespace Budget
variable (budget : Budget c m T)
include budget

public theorem comparison (s : c ∉ attracting) (e : (quad c)^[m+1] z = 0)
    (h : 4*T*‖z‖^2 ≤ 1) :
    ‖critical m c‖ ≤ 2*‖z‖^2*‖dyn c m‖ ∧
      ‖z‖^2*‖dyn c m‖ ≤ 2*‖critical m c‖ := by
  obtain ⟨ξ,r,p⟩ := square_reciprocal s e h
  have t := congrArg norm (displacement s r (budget.avoid p).ne)
  rw [e,zero_sub,norm_mul,norm_neg] at t
  rw [← t]
  have L := reciprocal_norm r
  constructor
  · have y : 1 ≤ 2*‖z‖^2*‖slope c ξ m‖ := by
      linarith only [L,mul_le_mul_of_nonneg_right (budget.lower p) (sq_nonneg ‖z‖)]
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) y
  have y : ‖z‖^2*‖slope c ξ m‖ ≤ 2 := by
    linarith only [L,mul_le_mul_of_nonneg_right (budget.upper p) (sq_nonneg ‖z‖)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right y (norm_nonneg _)

public theorem scale (s : c ∉ attracting) (e : (quad c)^[m+1] z = 0)
    (h : 4*T*‖z‖^2 ≤ 1) :
    ‖critical m c‖ ≤ 2*‖mulAt c z (m+1)‖*‖z‖ ∧
      ‖mulAt c z (m+1)‖*‖z‖ ≤ 6*‖critical m c‖ := by
  obtain ⟨ξ,r,p⟩ := square_reciprocal s e h
  obtain ⟨g,k⟩ := (budget.avoid p).two_sided s r e (budget.small p)
  obtain ⟨x,y⟩ := budget.comparison s e h
  have v := norm_pos_iff.mpr (LocalSize.no_zero s m)
  have q := mul_nonneg (norm_nonneg (mulAt c z (m+1))) (norm_nonneg z)
  constructor
  · apply le_of_mul_le_mul_right _ v
    linarith only [g,mul_le_mul_of_nonneg_left y q]
  apply le_of_mul_le_mul_right _ v
  linarith only [k,mul_le_mul_of_nonneg_left x q]

public theorem derivative (s : c ∉ attracting) (e : (quad c)^[m+1] z = 0)
    (h : 4*T*‖z‖^2 ≤ 1) :
    ‖dyn c (m+1)‖ ≤ 16*‖mulAt c z (m+1)‖^2 ∧
      ‖mulAt c z (m+1)‖^2 ≤ 36*‖dyn c (m+1)‖ := by
  have v := norm_pos_iff.mpr (LocalSize.no_zero s m)
  have w := norm_pos_iff.mpr (regular s m)
  obtain ⟨x,y⟩ := budget.comparison s e h
  obtain ⟨g,k⟩ := budget.scale s e h
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  constructor
  · apply le_of_mul_le_mul_right _ v
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.le g 2) w.le,
      mul_le_mul_of_nonneg_left y (sq_nonneg ‖mulAt c z (m+1)‖)]
  apply le_of_mul_le_mul_right _ v
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) k 2) w.le,
    mul_le_mul_of_nonneg_left x (sq_nonneg ‖mulAt c z (m+1)‖)]

end Budget

end Signed

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
