module

public import MandelbrotArea.RescaleCorners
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
# Clearance at the two ends on the logarithmic plane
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
open Growth.Grid Growth.Grid.Paint
variable {M η : ℝ} {P : ℂ → Prop}

public lemma at_left (s : Coherent S M ε) (v : r ≤ Real.exp (-M)/4)
    (u : Real.exp (-R) ≤ 1/2) (t : Real.exp (-R) ≤ Real.exp (-M)/2)
    (h : z.re = -R) :
    OpenLane S r z ∧ dist (bridgeAt z) 1 ≤ 2*Real.exp (-R) := by
  have g : ‖exp z‖ = Real.exp (-R) := by rw [Complex.norm_exp,h]
  constructor
  · intro x a
    rw [dist_comm,dist_eq_norm]
    linarith only [v,g,t,(pole_bounds (s.bound x a)).1,norm_sub_norm_le (exp x) (exp z),
      Real.exp_pos (-M)]
  have e : 1/2 ≤ ‖1-exp z‖ := by
    have q := norm_sub_norm_le (1:ℂ) (exp z)
    rw [norm_one] at q
    linarith only [q,g,u]
  have d : 0 < ‖1-exp z‖ := by linarith only [e]
  rw [dist_eq_norm,bridgeAt,← one_div,div_sub_one (norm_pos_iff.mp d),sub_sub_cancel,
    norm_div,g,div_le_iff₀ d]
  linarith only [mul_le_mul_of_nonneg_left e (Real.exp_pos (-R)).le]

public lemma at_right (s : Coherent S M ε) (v : r ≤ Real.exp (-M)/4)
    (t : 2*(1+Real.exp M) ≤ Real.exp R) (h : z.re = R) :
    OpenLane S r z ∧ dist (bridgeAt z) 0 ≤ 2*Real.exp (-R) := by
  have g : ‖exp z‖ = Real.exp R := by rw [Complex.norm_exp,h]
  constructor
  · intro x a
    have m := (norm_nonneg _).trans (s.bound _ a)
    rw [dist_eq_norm]
    linarith only [v,g,t,(pole_bounds (s.bound x a)).2.1,norm_sub_norm_le (exp z) (exp x),
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr m),Real.exp_pos M]
  have e := norm_sub_norm_le (exp z) (1:ℂ)
  rw [norm_one,norm_sub_rev] at e
  have d : Real.exp R ≤ 2*‖1-exp z‖ := by linarith only [t,g,e,Real.exp_pos M]
  have a : 0 < ‖1-exp z‖ := by linarith only [d,Real.exp_pos R]
  rw [dist_zero_right,bridgeAt,norm_inv,Real.exp_neg,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ a (Real.exp_pos R),one_mul]
  exact d

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
