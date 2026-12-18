module

public import MandelbrotArea.PerturbIncrement
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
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
# The first-order limit forced by a stationary attracting multiplier
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {X Y A B : ℕ → ℂ} {P Q : ℂ → ℂ}

public lemma scale_difference (q : P 0 = 0) (w : Q 0 = 0)
    (p : x ≠ 0) (d : P x ≠ 0) :
    (Q x + deriv P x * y) / P x - y / x =
      (deriv P x / dslope P 0 x - 1)*(y/x) + dslope Q 0 x / dslope P 0 x := by
  rw [dslope_of_ne _ p,dslope_of_ne _ p,slope_def_field,slope_def_field,
    q,w,sub_zero,sub_zero,sub_zero]
  field_simp
  ring

public lemma first_order (q : AnalyticAt ℂ P 0) (w : AnalyticAt ℂ Q 0)
    (z : P 0 = 0) (v : Q 0 = 0) (d : deriv P 0 ≠ 0) (e : deriv Q 0 = 0)
    (t : Tendsto X atTop (𝓝 0)) (u : ∀ n, X n ≠ 0)
    (l : r < 1) (b : ∀ᶠ n in atTop, ‖X (n+1)‖ ≤ r*‖X n‖)
    (g : ∀ᶠ n in atTop, X (n+1) = P (X n) ∧ Y (n+1) = Q (X n) + deriv P (X n)*Y n) :
    ∃ a, Tendsto (fun n ↦ Y n/X n) atTop (𝓝 a) := by
  have m : dslope P 0 0 ≠ 0 := by rwa [dslope_same]
  let C := fun x ↦ deriv P x/dslope P 0 x - 1
  let D := fun x ↦ dslope Q 0 x/dslope P 0 x
  have c : AnalyticAt ℂ C 0 := (q.deriv.div q.dslope m).sub analyticAt_const
  have f : AnalyticAt ℂ D 0 := w.dslope.div q.dslope m
  apply increment c f (by simp [C,d]) (by simp [D,e]) t l b
  filter_upwards [g] with i hi
  rw [hi.1,hi.2]
  exact scale_difference z v (u i) (by rw [← hi.1];exact u _)

public structure Stationary (F : ℂ × ℂ → ℂ) (a : ℂ) : Prop where
  analytic : AnalyticAt ℂ F (a,0)
  fixes : ∀ᶠ s in 𝓝 a, F (s,0) = 0
  regular : deriv (fun z ↦ F (a,z)) 0 ≠ 0
  still : deriv (fun t ↦ deriv (fun z ↦ F (t,z)) 0) a = 0

public theorem Stationary.limit {Z : ℕ → ℂ → ℂ} (h : Stationary F a)
    (q : ∀ i, AnalyticAt ℂ (Z i) a) (t : Tendsto (fun i ↦ Z i a) atTop (𝓝 0))
    (u : ∀ i, Z i a ≠ 0) (p : r < 1)
    (b : ∀ᶠ i in atTop, ‖Z (i+1) a‖ ≤ r*‖Z i a‖)
    (g : ∀ i, ∀ᶠ s in 𝓝 a, Z (i+1) s = F (s,Z i s)) :
    ∃ w, Tendsto (fun i ↦ deriv (Z i) a/Z i a) atTop (𝓝 w) := by
  let P := fun z ↦ F (a,z)
  have j : AnalyticAt ℂ P 0 := h.analytic.comp_of_eq
    (show AnalyticAt ℂ (fun z ↦ (a,z)) 0 from analyticAt_const.prod analyticAt_id) rfl
  have e : changeAt F a 0 = 0 := by
    have d : (fun s ↦ F (s,0)) =ᶠ[𝓝 a] fun _ ↦ 0 := h.fixes
    rw [changeAt,horizontal h.analytic,d.deriv_eq,deriv_const',zero_mul]
  have k : Tendsto (fun i ↦ (a,Z i a)) atTop (𝓝 (a,0)) := tendsto_const_nhds.prodMk_nhds t
  refine first_order (Y:=fun i ↦ deriv (Z i) a) j (change_analytic h.analytic)
    h.fixes.self_of_nhds e h.regular ((mixed h.analytic).trans h.still) t u p b ?_
  filter_upwards [k.eventually h.analytic.eventually_analyticAt] with i hi
  have d := vertical_change (a:=a) (z:=Z i a) hi (q i).differentiableAt.hasDerivAt rfl
  exact ⟨(g i).self_of_nhds,(d.congr_of_eventuallyEq (g i)).deriv⟩

end
end MandelbrotArea.Periods.Perturbation
