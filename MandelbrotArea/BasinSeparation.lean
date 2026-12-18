module

public import MandelbrotArea.BasinReverse
public import MandelbrotArea.CenterSeparation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Separation of every earlier critical value throughout the component

The squared source coordinate gives a round forbidden disk about
the critical value. Its radius at the center recovers the constant
from odd centered lifts.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

variable {j : ℕ}

namespace Pull
variable {φ ψ : ℂ → ℂ} (h : Pull c p n U V φ ψ w)
include h

public lemma approaches (u : ∀ x ∈ V, Approaches c p (n+1) x)
    (m : quad c z ∈ tailChart c n U ψ '' disk) : Approaches c p (n+1) z := by
  obtain ⟨y,hy,eq⟩ := m
  have t := h.toCharts.tail_equation hy
  rw [eq,← iterate_succ_apply] at t
  exact (Approaches.back 1).mp (u _ (t.symm ▸ h.target.bij.mapsTo hy))

public lemma avoided (u : ∀ x ∈ V, Approaches c p (n+1) x)
    (m : ¬Approaches c p (n+1) z) : ‖deriv φ 0‖ ≤ 2*‖z‖ := by
  by_contra! l
  apply m
  apply h.approaches u
  apply koebe_quarter' h.toCharts.tail_analytic h.toCharts.tail_inj
  have t := mul_left_cancel₀ h.toCharts.nonzero
    (h.toCharts.tail_deriv.trans h.toCharts.derivative)
  rw [mem_ball,dist_eq_norm,t,h.toCharts.tail_zero,quad,add_sub_cancel_right,norm_pow,norm_pow]
  linarith [pow_lt_pow_left₀ l (by positivity) (by decide : 2 ≠ 0)]

public lemma radius_lower {k : ℝ} (b : 0 < ‖mulAt c p (n+1)‖)
    (l : k*‖mulAt c p (n+1)‖ < 1)
    (m : 2*‖w‖ ≤ k*‖mulAt c p (n+1)‖*(1+‖w‖^2)) :
    (1-k*‖mulAt c p (n+1)‖)^2 ≤ k*‖dyn c n‖*‖deriv φ 0‖ := by
  apply (mul_le_mul_iff_right₀ (mul_pos b (show 0 < 1+‖w‖^2 by positivity))).mp
  linarith [h.limiting l m,mul_le_mul_of_nonneg_right m
    (mul_nonneg (norm_nonneg (dyn c n)) (norm_nonneg (deriv φ 0)))]

end Pull

namespace Phase
variable (h : Phase c p n)
include h

public theorem outside (b : 0 < ‖mulAt c p (n+1)‖)
    (m : ¬Approaches c p (n+1) z) : (1-‖mulAt c p (n+1)‖)^2 ≤ 2*‖dyn c n‖*‖z‖ := by
  have t := near_one ‖mulAt c p (n+1)‖
  have d : Tendsto (fun k : ℝ ↦ 1-k*‖mulAt c p (n+1)‖)
      (𝓝[>] 1) (𝓝 (1-‖mulAt c p (n+1)‖)) := tendsto_const_nhds.sub t
  apply le_of_tendsto_of_tendsto (d.pow 2) (near_one (2*‖dyn c n‖*‖z‖))
  filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds h.multiplier_lt)] with k hk small
  obtain ⟨U,V,φ,ψ,w,a,u,y⟩ := h.almost_in hk small
  have i : 0 < k := zero_lt_one.trans hk
  exact (a.radius_lower b small y).trans (by
    linarith [mul_le_mul_of_nonneg_left (a.avoided u m)
      (show 0 ≤ k*‖dyn c n‖ by positivity)])

public theorem earlier (l : j < n) :
    (1-‖mulAt c p (n+1)‖)^2 ≤ 2*‖dyn c n‖*‖critical j c‖ := by
  rcases (norm_nonneg (mulAt c p (n+1))).eq_or_lt with t|t
  · have v : ∀ i < n, critical i c ≠ 0 :=
      fun i u e ↦ h.excludes i u (e.symm ▸ h.selected)
    have a := h.height
    rw [← t,J,H,norm_mul,norm_mul] at a
    have y : critical n c = 0 := by
      by_contra w
      have b := norm_pos_iff.mpr w
      have k := norm_pos_iff.mpr (dyn_before_return v)
      norm_num at a
      nlinarith
    simpa [← t] using early y v l
  exact h.outside t (h.excludes _ l)

end Phase

public theorem separation_disk (a : ↑centers) (t : z ∈ disk) (l : j < index a) :
    (1-‖z‖)^2 ≤ 2*‖dyn ((inverseBranch a).g z) (index a)‖ *
      ‖critical j ((inverseBranch a).g z)‖ := by
  obtain ⟨h,e⟩ := (inverseBranch a).multiplier t
  obtain ⟨y,u,v,r⟩ := critical_phase h
  have m := Phase.earlier ⟨NeutralCycle.layer_graph a t,u,v⟩ l
  rwa [r,mulAt,e] at m

end
end MandelbrotArea.Periods.ReturnJet
