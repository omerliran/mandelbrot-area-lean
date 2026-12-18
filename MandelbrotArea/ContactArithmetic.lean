module

public import MandelbrotArea.ContactResolution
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
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial arithmetic for a local upper bound and a center test

The argument is c-z. All coefficients are obtained with arithmetic
at the single input parameter.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

namespace LocalSize
open scoped ComplexConjugate
variable {a b : ℂ} {δ : ℝ}


open Polynomial

@[expose] public def valueP (c : ℂ) : ℕ → ℂ[X]
  | 0 => Polynomial.C c-X
  | i+1 => (valueP c i)^2 + (Polynomial.C c-X)

@[expose] public def slopeP (c : ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | i+1 => 2 * valueP c i * slopeP c i + 1

@[expose] public def dynP (c : ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | i+1 => 2 * valueP c i * dynP c i

public lemma eval_valueP (c z : ℂ) (n : ℕ) :
    (valueP c n).eval z = critical n (c-z) := by
  induction n with
  | zero => simp [valueP,critical]
  | succ n ih => simp [valueP,ih,critical]

public lemma eval_slopeP (c z : ℂ) (n : ℕ) :
    (slopeP c n).eval z = deriv (critical n) (c-z) := by
  induction n with
  | zero => simp [slopeP,critical]
  | succ n ih => simp [slopeP,ih,eval_valueP,param_succ]

public lemma eval_dynP (c z : ℂ) (n : ℕ) :
    (dynP c n).eval z = dyn (c-z) n := by
  induction n with
  | zero => rw [dynP,eval_one]; rfl
  | succ n ih => simp [dynP,ih,eval_valueP,dyn_succ]

@[expose] public def price (c : ℂ) (n : ℕ) (r : ℝ) :=
  ∑ j ∈ Finset.range ((dynP c n).natDegree+1), ‖(dynP c n).coeff j‖*r^j

public lemma price_bound (v : z ∈ sphere c r) (n : ℕ) :
    ‖dyn z n‖ ≤ price c n r := by
  have h : ‖c-z‖ = r := by rw [← dist_eq_norm,dist_comm]; exact mem_sphere.mp v
  have e := eval_dynP c (c-z) n
  rw [sub_sub_cancel,eval_eq_sum_range] at e
  rw [← e]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun i _ ↦ by rw [norm_mul,norm_pow,h]

public lemma poly_coeff (P : ℂ[X]) (j : ℕ) :
    MandelbrotArea.coeff (fun z ↦ P.eval z) j = P.coeff j := by
  let N := P.natDegree+j+1
  let f := fun i (z : ℂ) ↦ z^i * P.coeff i
  have e : (fun z ↦ P.eval z) = fun z ↦ ∑ i ∈ Finset.range N, f i z := by
    funext z
    rw [eval_eq_sum_range' (show P.natDegree < N by unfold N; omega)]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have a (i) (_ : i ∈ Finset.range N) : AnalyticAt ℂ (f i) 0 :=
    (analyticAt_id.fun_pow i).mul analyticAt_const
  rw [e,Recovery.finite_coeff _ f a,Finset.sum_eq_single_of_mem j
    (Finset.mem_range.mpr (show j < N by unfold N; omega))]
  · unfold f
    rw [coeff_shift analyticAt_const,ite_eq_left le_rfl,Nat.sub_self]
    simp [MandelbrotArea.coeff]
  intro i _ h
  unfold f
  rw [coeff_shift analyticAt_const]
  split
  · simp [MandelbrotArea.coeff,iteratedDeriv_const,
      show j-i ≠ 0 by omega]
  rfl

end LocalSize

end
end MandelbrotArea.Periods.Renorm.Visits
