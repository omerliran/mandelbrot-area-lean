module

public import MandelbrotArea.DoubleDifference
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
# First and second derivatives of the precritical height

There is no assumption on the size of a disk of continuation.
A local analytic solution of the precritical equation is enough.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

private lemma derivatives (au : AnalyticAt ℂ u a) (av : AnalyticAt ℂ v a)
    (b : u a = 0) (e : f =ᶠ[𝓝 a] fun x ↦ u x ^ 2 * v x) :
    deriv f a = 0 ∧ deriv (deriv f) a = 2 * deriv u a ^ 2 * v a := by
  have w : deriv f =ᶠ[𝓝 a] fun x ↦ 2*u x * deriv u x * v x + u x ^ 2 * deriv v x := by
    filter_upwards [e.eventuallyEq_nhds,au.eventually_analyticAt,av.eventually_analyticAt]
      with x r s t
    rw [r.deriv_eq]
    simpa using ((s.differentiableAt.hasDerivAt.fun_pow 2).fun_mul t.differentiableAt.hasDerivAt).deriv
  have d := au.differentiableAt.hasDerivAt
  have m := av.differentiableAt.hasDerivAt
  have q := (((d.const_mul 2).fun_mul au.deriv.differentiableAt.hasDerivAt).fun_mul m).fun_add
    ((d.fun_pow 2).fun_mul av.deriv.differentiableAt.hasDerivAt)
  rw [w.eq_of_nhds,w.deriv_eq,q.deriv]
  simp only [b,Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_pow (by decide : 2 ≠ 0)]
  constructor <;> ring

public structure Shadow (n : ℕ) (a : ℂ) (g : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ g a
  base : g a = a
  equation : ∀ᶠ x in 𝓝 a, (quad x)^[n] (g x) = 0

namespace Shadow

variable (h : Shadow n a g)
include h

public lemma center : critical n a = 0 := by
  have e := h.equation.self_of_nhds
  rwa [h.base,← critical_eq] at e

public lemma slope :
    deriv (K n g) a = (1 - deriv g a) * dyn a n ^ 2 := by
  have s := (position analyticAt_id h.analytic n).2
  unfold K
  simpa [h.base,dyn] using!
    (((hasDerivAt_id' a).fun_sub h.analytic.differentiableAt.hasDerivAt).fun_mul
      (s.differentiableAt.hasDerivAt.fun_pow 2)).deriv

public theorem jets :
    deriv (J n) a = 2*deriv (K n g) a ∧
    deriv (deriv (J n)) a = 2*deriv (deriv (K n g)) a +
      6*(1-deriv g a)^2 * deriv (deriv ((quad a)^[n])) a * dyn a n := by
  have e : (fun x ↦ J n x - 2*K n g x) =ᶠ[𝓝 a] fun x ↦
      (x-g x)^2 * (2 * defectFactor n x (g x)) := by
    filter_upwards [h.equation] with x hx
    rw [J,← mul_sub,difference hx,mul_left_comm]
  have d := (hasDerivAt_id' a).fun_sub h.analytic.differentiableAt.hasDerivAt
  obtain ⟨u,v⟩ := derivatives (u:=fun x ↦ x-g x) (v:=fun x ↦ 2*defectFactor n x (g x)) (analyticAt_id.sub h.analytic)
    (analyticAt_const.mul (defectFactor_analytic h.analytic n))
    (show a - g a = 0 by rw [h.base,sub_self]) e
  have t := ReturnJet.analytic n a
  have y := K_analytic h.analytic n
  have p : deriv (fun x ↦ J n x - 2*K n g x) =ᶠ[𝓝 a]
      fun x ↦ deriv (J n) x - 2 * deriv (K n g) x := by
    filter_upwards [t.eventually_analyticAt,y.eventually_analyticAt] with x m l
    exact (m.differentiableAt.hasDerivAt.fun_sub (l.differentiableAt.hasDerivAt.const_mul 2)).deriv
  rw [p.eq_of_nhds] at u
  rw [p.deriv_eq,(t.deriv.differentiableAt.hasDerivAt.fun_sub
    (y.deriv.differentiableAt.hasDerivAt.const_mul 2)).deriv,d.deriv,h.base,defectFactor_at] at v
  exact ⟨sub_eq_zero.mp u,by linear_combination v⟩

public theorem raw : 2 * deriv (K n g) a = centerDerivative a n :=
  h.jets.1.symm.trans (first h.center)

end Shadow

end
end MandelbrotArea.Periods.ReturnJet
