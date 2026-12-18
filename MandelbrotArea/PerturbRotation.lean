module

public import MandelbrotArea.PerturbCenter
public import MandelbrotArea.PerturbStationary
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
# Rotating a marked attracting cycle and its continuation
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

public structure Inside (F : ℂ × ℂ → ℂ) (k : ℕ) (a x : ℂ) : Prop extends Confined F a x where
  pos : 0 < k
  exact : minimalPeriod (act F a) x = k
  attracting : ‖mult F k a x‖ < 1

public structure Moving (F : ℂ × ℂ → ℂ) (k : ℕ) (a : ℂ) (f : ℂ → ℂ) : Prop where
  inside : Inside F k a (f a)
  analytic : AnalyticAt ℂ f a
  fixes : ∀ᶠ s in 𝓝 a, (act F s)^[k] (f s) = f s

namespace Inside
variable (h : Inside F k a x)
include h

public lemma periodic : IsPeriodicPt (act F a) k x :=
  h.exact ▸ isPeriodicPt_minimalPeriod _ _

public lemma fixed : (act F a)^[k] x = x := h.periodic

public lemma weight (i : ℕ) : mult F k a ((act F a)^[i] x) = mult F k a x := by
  have l : k-1+1 = k := Nat.sub_add_cancel h.pos
  induction i with
  | zero => rfl
  | succ i ih =>
    let y := (act F a)^[i] x
    have t : Confined F a y := h.toConfined.shift i
    have u := (t.shift 1).chain 1 (k-1)
    have f : (act F a)^[k] y = y := h.periodic.apply_iterate i
    have v := t.chain (k-1) 1
    rw [l] at v
    rw [add_comm 1,l,← iterate_add_apply (act F a) (k-1) 1,l,f] at u
    rw [iterate_succ_apply',← ih]
    change mult F k a (act F a y) = mult F k a y
    rw [v]
    exact u.trans (mul_comm _ _)

public lemma rotate (i : ℕ) : Inside F k a ((act F a)^[i] x) := by
  refine ⟨h.toConfined.shift i,h.pos,?_,?_⟩
  · rw [minimalPeriod_apply_iterate (mk_mem_periodicPts h.pos h.periodic),h.exact]
  · rw [h.weight];exact h.attracting

public lemma continuation : ∃ f, Moving F k a f ∧ f a = x := by
  let G : ℂ × ℂ → ℂ := fun z ↦ turn F k z.1 z.2 - z.2
  have q : AnalyticAt ℂ G (a,x) := (h.analytic k).sub analyticAt_snd
  have d : deriv (fun y ↦ G (a,y)) x ≠ 0 := by
    have j : HasDerivAt (fun y ↦ G (a,y)) (mult F k a x - 1) x :=
      (h.slice k).differentiableAt.hasDerivAt.fun_sub (hasDerivAt_id' _)
    rw [j.deriv]
    exact sub_ne_zero.mpr (fun e ↦ h.attracting.ne (by rw [e,norm_one]))
  obtain ⟨f,af,b,t⟩ := implicit_zero q (sub_eq_zero.mpr h.fixed) d
  exact ⟨f,⟨by rw [b];exact h,af,t.mono fun _ e ↦ sub_eq_zero.mp e⟩,b⟩

end Inside

end
end MandelbrotArea.Periods.Perturbation
