module

public import MandelbrotArea.ReturnJetGap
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
The squared ratio between the third and second returns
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

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open ReturnRatio

public lemma double_jet (u : AnalyticAt ℂ f a) (v : AnalyticAt ℂ g a)
    (t : f a = 0) (l : g a = 0) :
    deriv (fun x ↦ 1+f x*g x) a = 0 ∧
    deriv (deriv (fun x ↦ 1+f x*g x)) a = 2*deriv f a*deriv g a := by
  have e : deriv (fun x ↦ 1+f x*g x) =ᶠ[𝓝 a] fun x ↦ deriv f x*g x+f x*deriv g x := by
    filter_upwards [u.eventually_analyticAt,v.eventually_analyticAt] with x m k
    exact ((m.differentiableAt.hasDerivAt.fun_mul k.differentiableAt.hasDerivAt).const_add 1).deriv
  constructor
  · rw [e.eq_of_nhds,t,l]; ring
  rw [e.deriv_eq,(((u.deriv.differentiableAt.hasDerivAt.fun_mul
    v.differentiableAt.hasDerivAt)).fun_add (u.differentiableAt.hasDerivAt.fun_mul
    v.deriv.differentiableAt.hasDerivAt)).deriv,t,l]
  ring

@[expose] public def shiftRatio (n : ℕ) (x : ℂ) :=
  (ratio n 2 x / ratio n 1 x)^2

public lemma shift_analytic (u : ratio n 1 x ≠ 0) :
    AnalyticAt ℂ (shiftRatio n) x :=
  ((ReturnRatio.analytic n 2 x).div (ReturnRatio.analytic n 1 x) u).pow 2

public theorem shift_jet (t : critical n a = 0) :
    deriv (shiftRatio n) a = 0 ∧
    deriv (deriv (shiftRatio n)) a = 2*(centerDerivative a n)^2 := by
  let g := fun x ↦ gapTerm n x*(ratio n 2 x+ratio n 1 x)/(ratio n 1 x)^2
  have z : ratio n 1 a ≠ 0 := by rw [at_zero t]; norm_num
  have v := ReturnRatio.analytic n 1 a
  have u : AnalyticAt ℂ g a :=
    ((gap_analytic _ _).mul ((ReturnRatio.analytic n 2 a).add v)).div
      (v.pow 2) (pow_ne_zero _ z)
  have d := (critical_entire n).analyticAt a
  have w : g a = 4 * dyn a n ^ 2 := by
    unfold g
    rw [gap_at t,at_zero t,at_zero t]
    ring
  have e : shiftRatio n =ᶠ[𝓝 a] fun x ↦ 1+critical n x*(critical n x*g x) := by
    filter_upwards [v.continuousAt.eventually_ne z] with x m
    rw [shiftRatio,div_pow]
    unfold g
    field_simp
    linear_combination (ratio n 2 x+ratio n 1 x) * gap_identity n x
  have b := double_jet d (d.fun_mul u) t (by rw [t,zero_mul])
  rw [e.deriv_eq,e.deriv.deriv_eq,b.1,b.2,
    (d.differentiableAt.hasDerivAt.fun_mul u.differentiableAt.hasDerivAt).deriv,w,t,
    centerDerivative]
  exact ⟨rfl,by ring⟩

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
