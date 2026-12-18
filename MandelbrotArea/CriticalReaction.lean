module

public import MandelbrotArea.CriticalEnergy
public import MandelbrotArea.SingleReturn
public import MandelbrotArea.DeepReturn
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The exact cost of each step of the parameter test

The factors are partial sums of the signed inverse derivatives.
Taking absolute values before forming these sums is unnecessary.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n i j k l q : ℕ} {R r B δ L C A t : ℝ}
  {I J : Finset ℕ}

open Expansion Julia Envelope Recurrence Rigidity.Moving

@[expose] public def signedSum (c : ℂ) (i : ℕ) :=
  ∑ j ∈ Finset.range (i+1), (dyn c j)⁻¹

@[expose] public def response (c : ℂ) (n i : ℕ) :=
  1 + 2 * ‖signedSum c i / signedSum c n‖

@[expose] public def fourth (c : ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, response c n i ^ 4

public lemma signedSum_norm (x : dyn c n ≠ 0) :
    ‖signedSum c n‖ = ‖deriv (critical n) c‖ / ‖dyn c n‖ := by
  rw [signedSum,← ratio_up_to x,norm_div]

public lemma signedSum_regular (a : dyn c n ≠ 0) (h : signedSum c n ≠ 0) :
    0 < ‖deriv (critical n) c‖ := by
  have v := norm_pos_iff.mpr h
  rw [signedSum_norm a] at v
  exact (div_pos_iff_of_pos_right (norm_pos_iff.mpr a)).mp v

public lemma step_size (a : dyn c n ≠ 0) (b : signedSum c n ≠ 0) (v : i ≤ n) :
    Return.scale c (Return.width c n) i + Return.linear c (Return.radius c n) i =
      Return.scale c (Return.width c n) i * response c n i := by
  have u := Return.dyn_before a v
  have A := norm_pos_iff.mpr a
  have D := norm_pos_iff.mpr u
  have m := signedSum_regular a b
  rw [response,norm_div,signedSum_norm u,signedSum_norm a]
  unfold Return.linear Return.radius Return.scale Return.width
  field_simp

public lemma step_identity (a : dyn c n ≠ 0) (b : signedSum c n ≠ 0) (e : critical n c ≠ 0)
    (l : i < n) (R δ : ℝ) :
    2*δ*R*Return.increment c (Return.radius c n) (Return.width c n) i =
      5 * ‖critical n c‖ * ((share c n R δ i / ‖critical i c‖) * response c n i ^ 2) := by
  have v := norm_pos_iff.mpr (Return.dyn_before a l.le)
  have k := norm_pos_iff.mpr e
  have r := norm_pos_iff.mpr a
  have t : 0 < ‖critical i c‖ := by
    apply norm_pos_iff.mpr
    intro x
    apply Return.dyn_before a l
    rw [dyn_succ,x,mul_zero,zero_mul]
  rw [Return.increment,step_size a b l.le,Return.scale_succ]
  unfold Return.scale Return.width share orbitRadius
  field_simp

end
end MandelbrotArea.Periods.Renorm.Visits
