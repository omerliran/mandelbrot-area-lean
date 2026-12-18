module

public import MandelbrotArea.PerturbDisk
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
# Analytic parameter dependence of the inverse chart
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

public lemma pull {U : Set ℂ} (o : IsOpen U)
    (q : ∀ w ∈ U, ∀ t, ‖t‖ < 32 → AnalyticAt ℂ F (w,t))
    (p : ∀ w ∈ U, Near (fun t ↦ F (w,t)) (f w))
    (a : AnalyticOnNhd ℂ g U) (b : ∀ w ∈ U, ‖g w - f w‖ ≤ 20) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h U ∧
      ∀ w ∈ U, ‖h w‖ < 32 ∧ F (w,h w) = g w ∧ ‖h w‖ ≤ ‖g w - f w‖ + 1/8 := by
  have ex (w : ℂ) : ∃ t, w ∈ U → ‖t‖ < 32 ∧ F (w,t) = g w ∧
      ‖t‖ ≤ ‖g w - f w‖ + 1/8 := by
    by_cases l : w ∈ U
    · obtain ⟨t,k⟩ := (p _ l).solve (b _ l)
      exact ⟨t,fun _ ↦ k⟩
    exact ⟨0,fun j ↦ (l j).elim⟩
  choose h he using ex
  refine ⟨h,?_,he⟩
  intro w hw
  have v := he w hw
  let A : ℂ × ℂ → ℂ := fun x ↦ F x - g x.1
  have r : AnalyticAt ℂ A (w,h w) := (q _ hw _ v.1).sub
    ((a _ hw).comp (show AnalyticAt ℂ Prod.fst (w,h w) from analyticAt_fst))
  have d : deriv (fun t ↦ A (w,t)) (h w) ≠ 0 := by
    have k : HasDerivAt (fun t ↦ A (w,t))
        (deriv (fun t ↦ F (w,t)) (h w)) (h w) :=
      ((p _ hw).ana (h w) (by linarith only [v.1])).differentiableAt.hasDerivAt.sub_const (g w)
    rw [k.deriv]
    exact (p _ hw).regular v.1
  obtain ⟨l,an,lw,e⟩ := implicit_zero r (sub_eq_zero.mpr v.2.1) d
  refine an.congr ?_
  have lt : ‖l w‖ < 32 := lw ▸ v.1
  filter_upwards [e,o.eventually_mem hw,an.continuousAt.norm.eventually_lt
    continuousAt_const lt] with t ht hu hk
  exact (p t hu).inject hk.le (he t hu).1.le
    ((sub_eq_zero.mp ht).trans (he t hu).2.1.symm)

@[expose] public def act (F : ℂ × ℂ → ℂ) (s z : ℂ) := F (s,z^2)

@[expose] public def value (F : ℂ × ℂ → ℂ) (s : ℂ) := act F s 0

public structure Small (F : ℂ × ℂ → ℂ) : Prop where
  ana : ∀ s, ‖s‖ ≤ 128 → ∀ y, ‖y‖ ≤ 128 → AnalyticAt ℂ F (s,y)
  err : ∀ s, ‖s‖ ≤ 128 → ∀ y, ‖y‖ ≤ 128 → ‖F (s,y)-y-s‖ ≤ 1/8

namespace Small
variable (h : Small F)
include h

public lemma section_near (p : ‖s‖ ≤ 128) : Near (fun t ↦ F (s,t)) s where
  ana := fun t q ↦ (h.ana s p t q).comp (analyticAt_const.prod analyticAt_id)
  err := h.err s p

public lemma value_near : Near (value F) 0 where
  ana := fun s p ↦ (h.ana s p (0^2) (by norm_num)).comp_of_eq
    (show AnalyticAt ℂ (fun t ↦ (t,(0:ℂ)^2)) s from analyticAt_id.prod analyticAt_const) rfl
  err := fun s p ↦ by simpa [value,act] using h.err s p 0 (by norm_num)

public lemma parameter {U : Set ℂ} (o : IsOpen U) (q : AnalyticOnNhd ℂ g U)
    (l : ∀ w ∈ U, ‖g w‖ ≤ 8) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧
      ∀ w ∈ U, ‖f w‖ ≤ 9 ∧ value F (f w) = g w := by
  have b (w) (hw : w ∈ U) : ‖g w-0‖ ≤ 20 := by rw [sub_zero]; linarith [l w hw]
  obtain ⟨f,af,v⟩ := pull (F:=fun x ↦ value F x.2) (f:=fun _ ↦ 0) o
    (fun w _ t ht ↦ (h.value_near.ana t (by linarith)).comp_of_eq
      (show AnalyticAt ℂ Prod.snd (w,t) from analyticAt_snd) rfl) (fun _ _ ↦ h.value_near) q b
  refine ⟨f,af,fun w hw ↦ ⟨?_,(v _ hw).2.1⟩⟩
  have e := (v w hw).2.2
  rw [sub_zero] at e
  linarith [e,l w hw]

end Small

end
end MandelbrotArea.Periods.Perturbation
