module

public import MandelbrotArea.TargetDepth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The full string of univalent disks along a return

The pullback of the target chart through each suffix avoids zero
except at the last step. Its derivative is the forward derivative
at the corresponding time times the derivative of the first chart.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


@[expose] public def track (c : ℂ) (n : ℕ) (U : Set ℂ) (ψ : ℂ → ℂ) (i : ℕ) :=
  (quad c)^[i] ∘ tailChart c n U ψ

namespace Charts

variable {c : ℂ} {n i : ℕ} {U V : Set ℂ} {φ ψ : ℂ → ℂ} (h : Charts c n U V φ ψ)
include h

public lemma track_value (i : ℕ) : track c n U ψ i 0 = critical i c := by
  rw [track,comp_apply,h.tail_zero,critical_eq]

public lemma track_analytic (i : ℕ) : AnalyticOnNhd ℂ (track c n U ψ i) disk :=
  fun w hw ↦ (iterate_entire c i _ (mem_univ _)).comp (h.tail_analytic w hw)

public lemma track_deriv (i : ℕ) :
    deriv (track c n U ψ i) 0 = dyn c i * deriv (tailChart c n U ψ) 0 := by
  rw [track,deriv_comp _ (iterate_entire c i _ (mem_univ _)).differentiableAt
    (h.tail_analytic _ center_mem).differentiableAt,h.tail_zero,(state c c i).2.deriv,dyn]

public lemma track_end (l : i ≤ n) {z : ℂ} (hz : z ∈ disk) :
    (quad c)^[n-i] (track c n U ψ i z) = ψ z := by
  rw [track,comp_apply,← iterate_add_apply,Nat.sub_add_cancel l,h.tail_equation hz]

public lemma track_inj (l : i ≤ n) : InjOn (track c n U ψ i) disk := by
  intro x hx y hy e
  apply h.target.bij.injOn hx hy
  rw [← h.track_end l hx,← h.track_end l hy,e]

public lemma track_nonzero (l : i < n) {z : ℂ} (hz : z ∈ disk) :
    track c n U ψ i z ≠ 0 := by
  intro e
  have t : (quad c)^[n-i] ∘ track c n U ψ i =ᶠ[𝓝 z] ψ := by
    filter_upwards [isOpen_ball.eventually_mem hz] with w hw
    exact h.track_end l.le hw
  have d := t.deriv_eq
  rw [deriv_comp _ (iterate_entire c _ _ (mem_univ _)).differentiableAt
    (h.track_analytic i z hz).differentiableAt,e] at d
  obtain ⟨k,r⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n-i ≠ 0)
  rw [r,(return_derivatives c k).1,zero_mul] at d
  exact h.target.bij.injOn.deriv_ne_zero isOpen_ball hz (h.target.analytic z hz) d.symm

public lemma track_radius (l : i < n) :
    ‖deriv ψ 0‖ * ‖dyn c i‖ ≤ 4*‖critical i c‖ * ‖dyn c n‖ := by
  have m : ‖deriv (track c n U ψ i) 0‖/4 ≤ ‖critical i c‖ := by
    by_contra! e
    have k := koebe_quarter (h.track_analytic i) (h.track_inj l.le)
    obtain ⟨w,hw,t⟩ := k (show (0:ℂ) ∈ _ from mem_ball.mpr
      (by rw [dist_zero_left,h.track_value]; exact e))
    exact h.track_nonzero l hw t
  rw [h.track_deriv,norm_mul] at m
  rw [← h.tail_deriv,norm_mul]
  linarith [mul_le_mul_of_nonneg_right m (norm_nonneg (dyn c n))]

end Charts

end
end MandelbrotArea.Periods.Renorm
