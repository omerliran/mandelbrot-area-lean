module

public import MandelbrotArea.PerturbNonzero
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
# Stability of the period along an attracting continuation
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

public lemma within (h : Small F) (p : ‖a‖ ≤ 5) (d : 0 < k)
    (t : ∀ i < k, ‖(act F a)^[i] x‖ ≤ 5)
    (b : (act F a)^[k] x = x) : Confined F a x := by
  have f : IsPeriodicPt (act F a) k x := b
  refine ⟨h,p,fun n ↦ ?_⟩
  rw [← f.iterate_mod_apply n]
  exact t _ (Nat.mod_lt n d)

public lemma least (d : 0 < k) (b : (act F a)^[k] x = x)
    (u : ∀ i ∈ Ioo 0 k, (act F a)^[i] x ≠ x) :
    minimalPeriod (act F a) x = k := by
  have f : IsPeriodicPt (act F a) k x := b
  exact le_antisymm (f.minimalPeriod_le d) (le_of_not_gt fun l ↦
    u _ ⟨f.minimalPeriod_pos d,l⟩ (isPeriodicPt_minimalPeriod _ _))

public lemma Inside.early (h : Inside F k a x) (i : ℕ) (l : i ∈ Ioo 0 k) :
    (act F a)^[i] x ≠ x := by
  intro e
  have p : IsPeriodicPt (act F a) i x := e
  exact l.2.not_ge (h.exact ▸ p.minimalPeriod_le l.1)

public lemma Moving.stable (h : Moving F k a f) :
    ∀ᶠ s in 𝓝 a, Inside F k s (f s) := by
  have b : ∀ᶠ s in 𝓝 a, ∀ i ∈ Iio k, ‖(act F s)^[i] (f s)‖ < 5 := by
    apply (eventually_all_finite (finite_Iio _)).mpr
    intro i _
    exact (h.trace i).continuousAt.norm.eventually_lt continuousAt_const
      ((h.inside.shift i).tight.trans (by norm_num))
  have d : ∀ᶠ s in 𝓝 a, ∀ i ∈ Ioo 0 k, (act F s)^[i] (f s) ≠ f s := by
    apply (eventually_all_finite (finite_Ioo _ _)).mpr
    intro i hi
    have t := ((h.trace i).continuousAt.sub h.analytic.continuousAt).eventually_ne
      (sub_ne_zero.mpr (h.inside.early i hi))
    exact t.mono fun _ ht ↦ sub_ne_zero.mp ht
  have q : AnalyticAt ℂ (fun s ↦ mult F k s (f s)) a :=
    (h.inside.toConfined.weight k).comp_of_eq (analyticAt_id.prod h.analytic) rfl
  have y : ∀ᶠ s in 𝓝 a, ‖s‖ < 5 := continuousAt_id.norm.eventually_lt continuousAt_const
    (h.inside.capture.1.interior.trans (by norm_num))
  filter_upwards [h.fixes,b,d,y,q.continuousAt.norm.eventually_lt
    continuousAt_const h.inside.attracting] with s hs t u v w
  exact ⟨within h.inside.small v.le h.inside.pos (fun i hi ↦ (t _ hi).le) hs,h.inside.pos,
    least h.inside.pos hs u,w⟩

public lemma Moving.speed (h : Moving F k a f) :
    (1-mult F k a (f a)) * deriv f a = deriv (fun s ↦ (act F s)^[k] (f a)) a := by
  have d := along_pair (h.inside.analytic k) (hasDerivAt_id' a)
    h.analytic.differentiableAt.hasDerivAt rfl rfl
  have t : (fun s ↦ (act F s)^[k] (f s)) =ᶠ[𝓝 a] f := h.fixes
  have j := (d.congr_of_eventuallyEq t.symm).deriv
  change deriv f a = deriv (fun s ↦ (act F s)^[k] (f a)) a * 1 +
    mult F k a (f a) * deriv f a at j
  linear_combination j

end
end MandelbrotArea.Periods.Perturbation
