module

public import MandelbrotArea.OrbitContact
public import MandelbrotArea.RecoverInverse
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
# A finite test for encountering a center from a jet at the test point

The logarithmic derivative records the inverse power sums of the
distances as complex numbers. Its coefficients can be found by
ordinary division of power series at the base point.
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


open CenterCount

@[expose] public def moment (c : ℂ) (n j : ℕ) :=
  coeff (fun z ↦ deriv (critical n) (c-z) / critical n (c-z)) j

public lemma logarithmic (e : critical n c ≠ 0) :
    deriv (critical n) c / critical n c = ∑ a ∈ params n 0, (c-a)⁻¹ := by
  have h : critical n = fun x ↦ (poly n 0).eval x := by
    ext x : 1
    rw [eval_poly,CenterCount.at_zero]
  rw [h,Polynomial.deriv]
  have t := (IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero
    (show (poly n 0).eval c ≠ 0 by rwa [← show critical n c = _ from congrFun h c])
  rw [t]
  unfold params Finset.sum
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (nodup (Nat.zero_le n))]
  simp only [one_div]

public lemma avoids (e : critical n c ≠ 0) (v : a ∈ params n 0) : c-a ≠ 0 := by
  rw [mem (Nat.zero_le n),CenterCount.at_zero] at v
  exact sub_ne_zero.mpr fun d ↦ e (d.symm ▸ v)

public theorem power_sums (e : critical n c ≠ 0) (j : ℕ) :
    moment c n j = ∑ a ∈ params n 0, ((c-a)^(j+1))⁻¹ := by
  let G := fun a z ↦ (c-a-z)⁻¹
  have v : ∀ a ∈ params n 0, AnalyticAt ℂ (G a) 0 := by
    intro a h
    exact (analyticAt_const.sub analyticAt_id).inv (by simpa using avoids e h)
  refine (coeff_congr (g:=fun z ↦ ∑ a ∈ params n 0, G a z) ?_ j).trans
    ((Recovery.finite_coeff _ G v j).trans ?_)
  · have u : ContinuousAt (fun z ↦ critical n (c-z)) 0 :=
      (critical_entire n _).continuousAt.comp (continuousAt_const.sub continuousAt_id)
    filter_upwards [u.eventually_ne (show critical n (c-0) ≠ 0 by simpa using e)] with z hz
    rw [logarithmic hz]
    exact Finset.sum_congr rfl (fun a _ ↦ by unfold G; rw [sub_right_comm])
  exact Finset.sum_congr rfl fun _ b ↦ geom_coeff (avoids e b) j

end LocalSize

end
end MandelbrotArea.Periods.Renorm.Visits
