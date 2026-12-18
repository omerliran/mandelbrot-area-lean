module

public import MandelbrotArea.OrbitQuotient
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
# A second-order identity with a factored error

At a center, pulling twice the critical return height back along the
inverse multiplier gives t minus a function divisible by the square
of the marked point. The remaining factor is explicit.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

public lemma defect_second (a : AnalyticAt ℂ u 0) (b : AnalyticAt ℂ v 0)
    (h : u 0 = 0) (e : f =ᶠ[𝓝 0] fun w ↦ w - (u w)^2 * v w) :
    deriv (deriv f) 0 = -2 * deriv u 0 ^ 2 * v 0 := by
  have y : deriv f =ᶠ[𝓝 0] fun w ↦
      1 - (2*u w*deriv u w*v w + (u w)^2*deriv v w) := by
    filter_upwards [e.eventuallyEq_nhds,a.eventually_analyticAt,b.eventually_analyticAt]
      with z m g j
    rw [m.deriv_eq]
    simpa using ((hasDerivAt_id' z).fun_sub
      ((g.differentiableAt.hasDerivAt.fun_pow 2).fun_mul j.differentiableAt.hasDerivAt)).deriv
  have da := a.differentiableAt.hasDerivAt
  have db := b.differentiableAt.hasDerivAt
  have w := ((((da.const_mul 2).fun_mul a.deriv.differentiableAt.hasDerivAt).fun_mul db).fun_add
    ((da.fun_pow 2).fun_mul b.deriv.differentiableAt.hasDerivAt)).const_sub 1
  rw [y.deriv_eq,w.deriv]
  simp only [h,Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_pow (by decide : 2 ≠ 0)]
  ring

@[expose] public def aux (n : ℕ) (c y : ℂ) :=
  2*(secant c (quad c y) c n * dyn c n + y*tangent c (quad c y) c n)

public lemma at_zero (c : ℂ) (n : ℕ) : aux n c 0 = 2 * (dyn c n)^2 := by
  simp [aux,quad,secant_diag,dyn,pow_two]

public lemma aux_analytic (a : AnalyticAt ℂ g z) (b : AnalyticAt ℂ p z) (n : ℕ) :
    AnalyticAt ℂ (fun w ↦ aux n (g w) (p w)) z := by
  have e := quotients a ((b.pow 2).add a) a n
  exact analyticAt_const.mul ((e.1.mul (position a a n).2).add (b.mul e.2))

public theorem defect (c y t : ℂ) (e : cycleSystem n (c,y) = (0,t)) :
    J n c = t - y^2 * aux n c y := by
  change ((orbit c y (n+1)).1-y, (orbit c y (n+1)).2) = (0,t) at e
  rw [Prod.mk.injEq,sub_eq_zero,(state _ _ _).1,iterate_succ_apply,← (state _ _ _).1,
    ← secant_diag,secant_shift,secant_diag] at e
  have r := secant_id c (quad c y) c n
  have j := tangent_id c (quad c y) c n
  rw [e.1,(state c c _).1,← critical_eq] at r
  have d : quad c y - c = y^2 := add_sub_cancel_right _ _
  rw [d] at r j
  rw [← e.2,J,H,aux,dyn]
  linear_combination -2*(orbit c c n).2*r - 2*y*j

end
end MandelbrotArea.Periods.ReturnJet
