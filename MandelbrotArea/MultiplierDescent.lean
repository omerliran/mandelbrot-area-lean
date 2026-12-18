module

public import MandelbrotArea.AttractingRay
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# A single analytic multiplier in the parameter coordinate

Initially select arbitrary roots. Their discontinuities disappear
because nearby local choices agree after applying the multiplier.
The derivative at the origin comes from the continuous leading term.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {d n : ℕ} {c : ℂ} {Y B L : ℂ → ℂ}

public lemma all_roots {α : Type} {f : Filter α} {P : ℂ → α → Prop}
    (p : 0 < d) (h : ∀ ω : ℂ, ω^d = 1 → ∀ᶠ x in f, P ω x) :
    ∀ᶠ x in f, ∀ ω : ℂ, ω^d = 1 → P ω x := by
  have t := (Polynomial.nthRootsFinset d (1:ℂ)).finite_toSet
  have e := t.eventually_all (l:=f) (p:=P)
  simpa only [Finset.mem_coe,Polynomial.mem_nthRootsFinset p] using e.mpr
    (fun ω hw ↦ h ω ((Polynomial.mem_nthRootsFinset p _).mp hw))

public lemma root_limit {r : ℂ → ℂ} (p : 0 < d) (hr : ∀ z, (r z)^d = z) :
    Tendsto r (𝓝 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  filter_upwards [ball_mem_nhds (0:ℂ) (pow_pos hp d)] with z hz
  rw [dist_zero_right,← pow_lt_pow_iff_left₀ (norm_nonneg _) hp.le p.ne',
    ← norm_pow,hr]
  exact mem_ball_zero_iff.mp hz

public lemma analytic_down {A : ℂ → ℂ} (p : 0 < d) (an : AnalyticAt ℂ B 0)
    (dif : DifferentiableAt ℂ A 0) (t : ∀ᶠ u in 𝓝 0, A (u^d) = B u) :
    AnalyticAt ℂ A 0 := by
  choose r hr using fun z : ℂ ↦ IsAlgClosed.exists_pow_nat_eq z p
  have l := root_limit p hr
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [l.eventually an.eventually_analyticAt,l.eventually t.eventually_nhds] with z a v
  by_cases e : z = 0
  · exact e.symm ▸ dif
  have ne : r z ≠ 0 := fun u ↦ e (by rw [← hr z,u,zero_pow p.ne'])
  have k := hasDerivAt_pow d (r z)
  have u : deriv (fun y : ℂ ↦ y^d) (r z) ≠ 0 := by
    rw [k.deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr p.ne') (pow_ne_zero _ ne)
  obtain ⟨g,b,w,_,q⟩ := scalar (analyticAt_id.fun_pow d) (hr z) u
  have j : Tendsto g (𝓝 z) (𝓝 (r z)) := w ▸ b.continuousAt
  apply (a.comp_of_eq b w).differentiableAt.congr_of_eventuallyEq
  filter_upwards [j.eventually v,q] with x hx gx
  rw [Function.comp_apply,← hx,show g x ^ d = x from gx]

namespace Expansion
variable (h : Expansion d B L)
include h

public lemma fiber (w : OnCycle c n d Y B) :
    ∀ᶠ u in 𝓝 0, ∀ v : ℂ, v^d = u^d → B v = B u := by
  have all := all_roots (P:=fun ω u ↦ B (ω*u) = B u) h.pos (fun _ ↦ h.rotation w)
  filter_upwards [all] with u hu v eq
  by_cases e : u = 0
  · rw [e,zero_pow h.pos.ne'] at eq
    rw [eq_zero_of_pow_eq_zero eq,e]
  have t : (v/u)^d = 1 := by rw [div_pow,eq,div_self (pow_ne_zero _ e)]
  simpa only [div_mul_cancel₀ _ e] using hu (v/u) t

public theorem descend (w : OnCycle c n d Y B) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A 0 = 1 ∧ deriv A 0 = L 0 ∧
      ∀ᶠ u in 𝓝 0, A (u^d) = B u := by
  choose r hr using fun z : ℂ ↦ IsAlgClosed.exists_pow_nat_eq z h.pos
  let A := B ∘ r
  have a0 : A 0 = 1 := by
    rw [show A 0 = B (r 0) from rfl,eq_zero_of_pow_eq_zero (hr 0),h.base]
  have t : ∀ᶠ u in 𝓝 0, A (u^d) = B u := (h.fiber w).mono fun u hu ↦ hu _ (hr _)
  have l := root_limit h.pos hr
  have j : HasDerivAt A (L 0) 0 := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply ((h.ct.tendsto.comp l).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin,(l.mono_left nhdsWithin_le_nhds).eventually h.form]
      with z ne e
    rw [slope_def_field,a0,sub_zero,show A z = B (r z) from rfl,e,hr,add_sub_cancel_left,
      mul_div_cancel_left₀ _ (mem_compl_singleton_iff.mp ne)]
    rfl
  exact ⟨A,analytic_down h.pos h.an j.differentiableAt t,a0,j.deriv,t⟩

end Expansion

end NeutralCycle

end
end MandelbrotArea.Periods
