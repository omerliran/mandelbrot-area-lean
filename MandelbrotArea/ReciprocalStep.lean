module

public import MandelbrotArea.ReciprocalOne
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The linear and quadratic increments under a quadratic map
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

public lemma prod_second (h : AnalyticAt ℂ f 0) (k : AnalyticAt ℂ g 0) :
    deriv (deriv (fun z ↦ f z * g z)) 0 =
      deriv (deriv f) 0 * g 0 + 2 * deriv f 0 * deriv g 0 + f 0 * deriv (deriv g) 0 := by
  have v : deriv (fun z ↦ f z*g z) =ᶠ[𝓝 0]
      fun z ↦ deriv f z * g z + f z * deriv g z := by
    filter_upwards [h.eventually_analyticAt,k.eventually_analyticAt] with z a b
    exact (a.differentiableAt.hasDerivAt.fun_mul b.differentiableAt.hasDerivAt).deriv
  have t := (h.deriv.differentiableAt.hasDerivAt.fun_mul k.differentiableAt.hasDerivAt).fun_add
    (h.differentiableAt.hasDerivAt.fun_mul k.deriv.differentiableAt.hasDerivAt)
  rw [v.deriv_eq,t.deriv]
  ring

public lemma coefficients (h : AnalyticAt ℂ f 0) (k : AnalyticAt ℂ g 0)
    (s : f 0 = 1) (t : g 0 = 1)
    (e : (fun z ↦ g z * (f z + w*z)) =ᶠ[𝓝 (0:ℂ)] fun z ↦ f z * f z) :
    deriv g 0 = deriv f 0 - w ∧
      deriv (deriv g) 0 / 2 = deriv (deriv f) 0 / 2 + w^2 := by
  let u := fun z ↦ f z + w*z
  have a : AnalyticAt ℂ u 0 := h.add (analyticAt_const.mul analyticAt_id)
  have b : u 0 = 1 := by simp [u,s]
  have d : deriv u =ᶠ[𝓝 0] fun z ↦ deriv f z + w := by
    filter_upwards [h.eventually_analyticAt] with z v
    simpa [u] using (v.differentiableAt.hasDerivAt.fun_add ((hasDerivAt_id' z).const_mul w)).deriv
  have x := e.deriv_eq
  have y := e.deriv.deriv_eq
  rw [(k.differentiableAt.hasDerivAt.fun_mul a.differentiableAt.hasDerivAt).deriv,
    (h.differentiableAt.hasDerivAt.fun_mul h.differentiableAt.hasDerivAt).deriv,
    d.eq_of_nhds,b,s,t] at x
  rw [prod_second k a,prod_second h h,b,t,s,d.deriv_eq,d.eq_of_nhds,(h.deriv.differentiableAt.hasDerivAt.add_const w).deriv] at y
  have m : deriv g 0 = deriv f 0 - w := by linear_combination x
  refine ⟨m,?_⟩
  rw [m] at y
  linear_combination y/2

public theorem Sheet.increments (s : Sheet f) (t : Sheet (quad a ∘ f)) (u : f 0 ≠ 0) :
    first (quad a ∘ f) = first f - deriv f 0 / (2*f 0) ∧
      second (quad a ∘ f) = second f + (deriv f 0 / (2*f 0))^2 := by
  apply coefficients (s.along _ Charts.center_mem) (t.along _ Charts.center_mem) s.one t.one
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z p using s.step t u p

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
