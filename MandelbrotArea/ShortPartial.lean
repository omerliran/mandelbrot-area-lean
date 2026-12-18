module

public import MandelbrotArea.ShortCycle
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

/-!
# The parameter derivative at a satellite attachment

Evaluate the quotient on the short multiplier branch. Its first
derivative gives both transversality and an exact scale at the attachment.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {a : ↑centers} {c p : ℂ} {m k : ℕ} {G : ℂ → ℂ}

namespace Drop
variable (h : Drop a c p m k)
include h

public theorem attachment {F : ℂ → ℂ × ℂ}
    (an : AnalyticAt ℂ F (mulAt c p m)) (b : F (mulAt c p m) = (c,p))
    (e : ∀ᶠ v in 𝓝 (mulAt c p m),
        point (F v).1 (F v).2 m = (F v).2 ∧ mulAt (F v).1 (F v).2 m = v) :
    dc (quotient m k) (c,p) * deriv (fun v ↦ (F v).1) (mulAt c p m) *
        (mulAt c p m - 1) * mulAt c p m = k := by
  let r := mulAt c p m
  have t := (an_quotient m k (c,p)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    r an.differentiableAt.hasDerivAt b.symm
  have l := t.fun_mul ((hasDerivAt_id' r).sub_const 1)
  have eq : (fun v ↦ (quotient m k ∘ F) v * (v-1)) =ᶠ[𝓝 r] fun v ↦ v^k - 1 := by
    filter_upwards [e] with v hv
    have j := at_short hv.1 k
    rw [hv.2] at j
    rw [Function.comp_apply,j,geom_sum_mul]
  have y := l.unique (((hasDerivAt_pow k r).sub_const 1).congr_of_eventuallyEq eq)
  rw [split,h.flat,zero_mul,add_zero,Function.comp_apply,show F r = (c,p) from b,h.root,
    zero_mul,add_zero] at y
  have u : deriv (fun v ↦ (F v).1) r = (deriv F r).1 := by
    have ht := (hasFDerivAt_fst (𝕜:=ℂ) (p:=F r)).comp_hasDerivAt r an.differentiableAt.hasDerivAt
    exact ht.deriv
  change dc (quotient m k) (c,p) * deriv (fun v ↦ (F v).1) r * (r-1) * r = k
  rw [u,y,mul_assoc,← pow_succ,Nat.sub_add_cancel (zero_lt_one.trans h.many),
    show r^k = 1 from h.power,mul_one]

public theorem transverse : dc (quotient m k) (c,p) ≠ 0 := by
  obtain ⟨F,b,w,e⟩ := h.local_short
  have l := h.attachment b w e
  intro z
  rw [z,zero_mul,zero_mul,zero_mul] at l
  exact (Nat.cast_ne_zero.mpr (zero_lt_one.trans h.many).ne') l.symm

end Drop

public structure Parametrizes (a : ↑centers) (c p : ℂ) (m k : ℕ) (G : ℂ → ℂ) : Prop
    extends Drop a c p m k where
  analytic : AnalyticAt ℂ G p
  base : G p = c
  unique : ∀ᶠ x in 𝓝 (c,p), quotient m k x = 0 → G x.2 = x.1
  solves : ∀ᶠ z in 𝓝 p, quotient m k (G z,z) = 0

public theorem Drop.parametrizes (h : Drop a c p m k) :
    ∃ G, Parametrizes a c p m k G := by
  obtain ⟨G,b,t,l,u⟩ := chart_mark (an_quotient m k (c,p)) h.root h.transverse
  exact ⟨G,h,b,t,l,u⟩

namespace Parametrizes

variable (h : Parametrizes a c p m k G)
include h

public theorem slope : deriv G p = 0 := by
  have t := (an_quotient m k (c,p)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq p
    (h.analytic.differentiableAt.hasDerivAt.prodMk (hasDerivAt_id' p))
    (Prod.ext h.base.symm rfl)
  have y := t.unique ((hasDerivAt_const p (0:ℂ)).congr_of_eventuallyEq h.solves)
  rw [split,h.flat,zero_mul,add_zero] at y
  exact (mul_eq_zero.mp y).resolve_left h.transverse

public theorem returns : ∀ᶠ z in 𝓝 p, point (G z) z (index a + 1) = z := by
  filter_upwards [h.solves] with z hz
  have e := factor m k (G z) z
  rw [← h.divides,hz,mul_zero] at e
  exact sub_eq_zero.mp e

public theorem varies : ¬ G =ᶠ[𝓝 p] fun _ ↦ c := by
  intro flat
  have loc : (quad c)^[index a+1] =ᶠ[𝓝 p] id := by
    filter_upwards [flat,h.returns] with z e t
    rw [show G z = c from e] at t
    exact t
  have an : AnalyticOnNhd ℂ ((quad c)^[index a+1]) univ :=
    fun z _ ↦ (an_move (index a+1) (c,z)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have t := an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id isPreconnected_univ
    (mem_univ p) loc
  have u := bounded h.inside (Nat.succ_pos _) (show IsPeriodicPt (quad c) (index a+1) 3 from
    t (mem_univ 3))
  norm_num at u

end Parametrizes

end NeutralCycle

end
end MandelbrotArea.Periods
