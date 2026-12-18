module

public import MandelbrotArea.ReturnDepth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Factoring out the critical squaring

An analytic identity first holds near zero by local inversion, then
on the whole source disk. The remaining n steps are injective on
the image of the source under the first quadratic step.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


public lemma inverse_analytic {G : ℂ → ℂ} {S : Set ℂ} {x : ℂ}
    (op : IsOpen S) (i : InjOn G S) (hx : x ∈ S) (b : AnalyticAt ℂ G x) :
    AnalyticAt ℂ (invFunOn G S) (G x) := by
  have d := i.deriv_ne_zero op hx b
  have k := b.analyticAt_localInverse d
  have l := (HasStrictDerivAt.eventually_left_inverse b.hasStrictDerivAt d).self_of_nhds
  have r := HasStrictDerivAt.eventually_right_inverse b.hasStrictDerivAt d
  have m := k.continuousAt.eventually (op.eventually_mem (l.symm ▸ hx))
  apply k.congr
  filter_upwards [r,m] with y hy ym
  exact (i ym (invFunOn_pos ⟨_,ym,hy⟩).1 (hy.trans (invFunOn_pos ⟨_,ym,hy⟩).2.symm))

namespace Charts

variable {c : ℂ} {n : ℕ} {U V : Set ℂ} {φ ψ : ℂ → ℂ} (h : Charts c n U V φ ψ)

public lemma neg_mem {z : ℂ} (hz : z ∈ disk) : -z ∈ disk := by
  simpa [disk] using (show ‖z‖ < 1 from mem_ball_zero_iff.mp hz)

include h

public theorem symmetry {z : ℂ} (hz : z ∈ disk) :
    quad c (φ (-z)) = quad c (φ z) := by
  have a : AnalyticOnNhd ℂ (fun w ↦ quad c (φ (-w))) disk := by
    intro w hw
    have t : AnalyticAt ℂ (fun z ↦ φ (-z)) w :=
      (h.source.analytic _ (neg_mem hw)).comp (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ -z) w)
    exact (t.fun_pow 2).fun_add analyticAt_const
  have b : AnalyticOnNhd ℂ (fun w ↦ quad c (φ w)) disk :=
    fun w hw ↦ ((h.source.analytic w hw).fun_pow 2).fun_add analyticAt_const
  have d : deriv ((quad c)^[n]) c ≠ 0 := by rw [(state c c n).2.deriv]; exact h.nonzero
  have t := HasStrictDerivAt.eventually_left_inverse
    (iterate_entire c n c (mem_univ _)).hasStrictDerivAt d
  have f := (a 0 center_mem).continuousAt
  have g := (b 0 center_mem).continuousAt
  have l : Tendsto (fun w ↦ quad c (φ (-w))) (𝓝 0) (𝓝 c) := by
    simpa only [neg_zero,h.center,quad,zero_pow (by decide : 2 ≠ 0),zero_add] using f.tendsto
  have r : Tendsto (fun w ↦ quad c (φ w)) (𝓝 0) (𝓝 c) := by
    simpa only [h.center,quad,zero_pow (by decide : 2 ≠ 0),zero_add] using g.tendsto
  refine a.eqOn_of_preconnected_of_eventuallyEq b (convex_ball _ _).isPreconnected
    center_mem ?_ hz
  filter_upwards [l.eventually t,r.eventually t,ball_mem_nhds (0:ℂ) one_pos] with w i j hw
  have e : (quad c)^[n+1] (φ (-w)) = (quad c)^[n+1] (φ w) := by
    rw [h.equation _ (neg_mem hw),h.equation w hw,neg_sq]
  rw [iterate_succ_apply,iterate_succ_apply] at e
  rw [e] at i
  exact i.symm.trans j

public theorem tail_injective : InjOn ((quad c)^[n]) (quad c '' U) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
  obtain ⟨z,hz,rfl⟩ := h.source.bij.surjOn hx
  obtain ⟨w,hw,rfl⟩ := h.source.bij.surjOn hy
  rw [← iterate_succ_apply,← iterate_succ_apply,h.equation z hz,h.equation w hw] at e
  have sqmem (v : ℂ) (hv : v ∈ disk) : v^2 ∈ disk := by
    rw [disk,mem_ball_zero_iff,norm_pow]
    exact pow_lt_one₀ (norm_nonneg v) (mem_ball_zero_iff.mp hv) (by decide)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.target.bij.injOn (sqmem z hz) (sqmem w hw) e) with
    p | p
  · rw [p]
  · rw [p,h.symmetry hw]

end Charts

end
end MandelbrotArea.Periods.Renorm
