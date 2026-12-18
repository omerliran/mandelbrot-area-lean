module

public import MandelbrotArea.RescaleTraverse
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
# Distances under the exponential and a linear fractional map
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

/-- Earlier punctures in coordinates where the two marks are zero
and one. The missing point at infinity corresponds to exp z = 1. -/
@[expose] public def Represents (S U : Set ℂ) :=
  ∀ y ∈ U, ∃ x ∈ S, (1-exp x)*y = 1

@[expose] public def bridgeAt (z : ℂ) := (1-exp z)⁻¹

public lemma edge_value (v : (1-exp x)*y = 1) : y = bridgeAt x := by
  exact eq_inv_of_mul_eq_one_right v

public lemma pole_bounds (m : ‖x‖ ≤ M) :
    Real.exp (-M) ≤ ‖exp x‖ ∧ ‖exp x‖ ≤ Real.exp M ∧
      ‖1-exp x‖ ≤ 1 + Real.exp M := by
  obtain ⟨h,k⟩ := abs_le.mp ((Complex.abs_re_le_norm x).trans m)
  have u : ‖exp x‖ ≤ Real.exp M := (Complex.norm_exp x).trans_le (Real.exp_le_exp.mpr k)
  exact ⟨by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr h,u,
    (norm_sub_le _ _).trans (by rw [norm_one];linarith only [u])⟩

public lemma marked (s : Coherent S M ε) (v : Represents S U) (t : y ∈ U) :
    Real.exp (-M)/(1+Real.exp M) ≤ dist y 0 ∧
    Real.exp (-M)/(1+Real.exp M) ≤ dist y 1 := by
  obtain ⟨x,u,e⟩ := v y t
  obtain ⟨l,_,k⟩ := pole_bounds (s.bound _ u)
  have q := (norm_nonneg _).trans (s.bound _ u)
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr q)
  have b : (1-exp x)*(y-1) = exp x := by rw [mul_sub,e,mul_one,sub_sub_cancel]
  have g := congrArg norm e
  have j := congrArg norm b
  rw [norm_mul,norm_one] at g
  rw [norm_mul] at j
  rw [dist_zero_right,dist_eq_norm,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact ⟨by linarith only [h,g,mul_le_mul_of_nonneg_right k (norm_nonneg y)],
    by linarith only [l,j,mul_le_mul_of_nonneg_right k (norm_nonneg (y-1))]⟩

public lemma project (s : Coherent S M ε) (e : OpenLane S r z) :
    r ≤ ‖1-exp z‖ := by
  have t := e _ s.zero
  rwa [Complex.exp_zero,dist_comm,dist_eq_norm] at t

public lemma quotient (a : 0 < ‖1-exp z‖) (v : (1-exp x)*y = 1) :
    dist (exp z) (exp x) = ‖1-exp z‖ * ‖1-exp x‖ * dist (bridgeAt z) y := by
  have b := norm_pos_iff.mp a
  rw [dist_eq_norm,dist_eq_norm,← norm_mul,← norm_mul]
  congr 1
  rw [mul_sub,bridgeAt,mul_assoc _ _ y,v,mul_one,mul_comm _ (1-exp x),
    mul_assoc,mul_inv_cancel₀ b,mul_one]
  ring

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
