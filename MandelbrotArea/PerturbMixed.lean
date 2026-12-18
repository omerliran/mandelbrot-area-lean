module

public import MandelbrotArea.LocalZero
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Mixed derivatives of a centered periodic return
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

@[expose] public def changeAt (F : ℂ × ℂ → ℂ) (a z : ℂ) :=
  fderiv ℂ F (a,z) (1,0)

public lemma change_analytic (h : AnalyticAt ℂ F (a,z)) :
    AnalyticAt ℂ (changeAt F a) z := by
  let p := ContinuousLinearMap.apply ℂ ℂ ((1:ℂ),(0:ℂ))
  have d : AnalyticAt ℂ (fun z ↦ fderiv ℂ F (a,z)) z :=
    h.fderiv.comp_of_eq (show AnalyticAt ℂ (fun x ↦ (a,x)) z from
      analyticAt_const.prod analyticAt_id) rfl
  exact (p.analyticAt _).comp d

public lemma mixed (h : AnalyticAt ℂ F (a,z)) :
    deriv (changeAt F a) z = deriv (fun t ↦ deriv (fun w ↦ F (t,w)) z) a := by
  let p := ContinuousLinearMap.apply ℂ ℂ ((1:ℂ),(0:ℂ))
  let q := ContinuousLinearMap.apply ℂ ℂ ((0:ℂ),(1:ℂ))
  have k := h.fderiv.differentiableAt.hasFDerivAt
  have i := k.comp_hasDerivAt_of_eq z ((hasDerivAt_const z a).prodMk (hasDerivAt_id' z)) rfl
  have j := k.comp_hasDerivAt_of_eq a ((hasDerivAt_id' a).prodMk (hasDerivAt_const a z)) rfl
  have v : (fun t ↦ deriv (fun w ↦ F (t,w)) z) =ᶠ[𝓝 a]
      fun t ↦ fderiv ℂ F (t,z) (0,1) := by
    have c : ContinuousAt (fun t ↦ (t,z)) a := continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [c.eventually h.eventually_analyticAt] with t ht
    rw [vertical (a:=t) (b:=z) ht,mul_one]
  have l : HasDerivAt (changeAt F a) (fderiv ℂ (fderiv ℂ F) (a,z) (0,1) (1,0)) z :=
    p.hasFDerivAt.comp_hasDerivAt z i
  have r : HasDerivAt (fun t ↦ fderiv ℂ F (t,z) (0,1))
      (fderiv ℂ (fderiv ℂ F) (a,z) (1,0) (0,1)) a :=
    q.hasFDerivAt.comp_hasDerivAt a j
  rw [v.deriv_eq,l.deriv,r.deriv]
  exact h.contDiffAt.isSymmSndFDerivAt_of_omega _ _

public lemma vertical_change (h : AnalyticAt ℂ F (a,z))
    (p : HasDerivAt f u a) (b : f a = z) :
    HasDerivAt (fun t ↦ F (t,f t)) (changeAt F a z + deriv (fun w ↦ F (a,w)) z * u) a := by
  have d := along_pair h (hasDerivAt_id' a) p rfl b
  rw [mul_one] at d
  rw [changeAt,horizontal h,mul_one]
  exact d

end
end MandelbrotArea.Periods.Perturbation
