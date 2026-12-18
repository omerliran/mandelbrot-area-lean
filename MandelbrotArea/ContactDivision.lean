module

public import MandelbrotArea.ContactArithmetic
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Computing the power sums by division

Keep the denominator fixed and recurse on the order of the numerator.
All divisions in the recurrence use the single critical value.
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


public lemma moment_rule (e : critical n c ≠ 0) (j : ℕ) :
    moment c n j = ((slopeP c n).coeff j -
      ∑ i ∈ Finset.range j, moment c n i * (valueP c n).coeff (j-i)) / critical n c := by
  let P := fun z ↦ critical n (c-z)
  let F := fun z ↦ deriv (critical n) (c-z)
  have u : AnalyticAt ℂ P 0 := ((critical_entire n).analyticAt _).comp
    (analyticAt_const.sub analyticAt_id)
  have v : AnalyticAt ℂ F 0 := ((critical_entire n).analyticAt _).deriv.comp
    (analyticAt_const.sub analyticAt_id)
  have p : P 0 ≠ 0 := by simpa [P] using e
  have a : (fun z ↦ F z / P z * P z) =ᶠ[𝓝 0] F := by
    filter_upwards [u.continuousAt.eventually_ne p] with z h using div_mul_cancel₀ _ h
  have b := coeff_congr a j
  rw [coeff_mul (f:=fun z ↦ F z / P z) (v.div u p) u,Finset.sum_range_succ,Nat.sub_self] at b
  have h (k : ℕ) : coeff P k = (valueP c n).coeff k := by
    rw [← poly_coeff]
    exact coeff_congr (Eventually.of_forall fun _ ↦ (eval_valueP _ _ _).symm) _
  have m : coeff F j = (slopeP c n).coeff j := by
    rw [← poly_coeff]
    exact coeff_congr (Eventually.of_forall fun _ ↦ (eval_slopeP _ _ _).symm) _
  have d : coeff P 0 = critical n c := by simp [P,coeff]
  rw [d,m,add_comm] at b
  simp only [h] at b
  exact (eq_div_iff e).mpr (eq_sub_iff_add_eq.mpr b)

@[expose] public def divide (c : ℂ) (n : ℕ) (j : ℕ) : ℂ :=
  ((slopeP c n).coeff j -
    ∑ i ∈ Finset.range j, if _ : i < j then divide c n i * (valueP c n).coeff (j-i)
      else 0) / critical n c
termination_by j

public theorem divide_eq (e : critical n c ≠ 0) (j : ℕ) : divide c n j = moment c n j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [divide,moment_rule e j]
    congr 2
    exact Finset.sum_congr rfl fun i h ↦ by
      rw [dite_eq_left (Finset.mem_range.mp h),ih i (Finset.mem_range.mp h)]

@[expose] public def passes (c : ℂ) (n : ℕ) (r : ℝ) :=
  ∃ i < 4*2^n, (2:ℝ)^n < r^((n+2)*(i+1)) * ‖divide c n ((n+2)*(i+1)-1)‖

public theorem passes_iff (e : critical n c ≠ 0) (r : ℝ) : passes c n r ↔ Signal c n r := by
  simp only [passes,divide_eq e,Signal]

end LocalSize

end
end MandelbrotArea.Periods.Renorm.Visits
