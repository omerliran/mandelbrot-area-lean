module

public import MandelbrotArea.BasinSeparation
public import MandelbrotArea.OrbitCharts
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
# A disk around every point of the critical orbit

Choose simultaneous charts whose source conformal radius is close
to the required bound. Every disk along the track belongs to the
phase obtained by advancing the attracting marking.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

variable {j : ℕ}

namespace Phase
variable (h : Phase c p n)
include h

public lemma radius {k : ℝ} (l : 1 < k) (small : k*‖mulAt c p (n+1)‖ < 1) :
    ∃ U V φ ψ, Charts c n U V φ ψ ∧ (∀ x ∈ V, Approaches c p (n+1) x) ∧
      (1-k*‖mulAt c p (n+1)‖)^2 ≤ k*‖dyn c n‖*‖deriv φ 0‖ := by
  obtain ⟨U,V,φ,ψ,w,d,u,m,y⟩ := h.controlled l small
  refine ⟨U,V,φ,ψ,d.toCharts,u,?_⟩
  rcases (norm_nonneg (mulAt c p (n+1))).eq_or_lt with b|b
  · rw [← b,mul_zero,zero_mul] at m
    have t := y (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
    rw [d.toCharts.derivative,norm_mul,norm_pow] at t
    apply (mul_le_mul_iff_left₀ d.source_radius).mp
    rw [← b]
    linarith
  exact d.radius_lower b small m

omit h in
public lemma in_phase (l : j ≤ n)
    (b : Approaches c p (n+1) ((quad c)^[n-j] z)) :
    Approaches c (point c p (j+1)) (n+1) z := by
  have t := b.forth (j+1)
  have e : point c ((quad c)^[n-j] z) (j+1) = ((quad c)^[n+1])^[1] z := by
    rw [point,← iterate_add_apply,show j+1+(n-j)=n+1 by omega,iterate_one]
  rw [e,Approaches.back] at t
  exact t

public lemma outside_disk (l : j ≤ n) (m : ¬Approaches c (point c p (j+1)) (n+1) z) :
    (1-‖mulAt c p (n+1)‖)^4*‖dyn c j‖ ≤ 4*‖dyn c n‖^2*dist z (critical j c) := by
  have t := near_one ‖mulAt c p (n+1)‖
  have y : Tendsto (fun k : ℝ ↦ 1-k*‖mulAt c p (n+1)‖)
      (𝓝[>] 1) (𝓝 (1-‖mulAt c p (n+1)‖)) := tendsto_const_nhds.sub t
  have g : Tendsto (fun k : ℝ ↦ k^2*(4*‖dyn c n‖^2*dist z (critical j c))) (𝓝[>] 1)
      (𝓝 (4*‖dyn c n‖^2*dist z (critical j c))) := by
    simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (1:ℝ)) (s := Ioi 1))).pow 2
      |>.mul_const (4*‖dyn c n‖^2*dist z (critical j c))
  apply le_of_tendsto_of_tendsto ((y.pow 4).mul_const ‖dyn c j‖) g
  filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds h.multiplier_lt)] with k hk small
  obtain ⟨U,V,φ,ψ,a,u,r⟩ := h.radius hk small
  have d : ‖deriv (track c n U ψ j) 0‖/4 ≤ dist z (critical j c) := by
    by_contra! v
    obtain ⟨w,hw,e⟩ := koebe_quarter (a.track_analytic j) (a.track_inj l)
      (show z ∈ _ from mem_ball.mpr (by rw [a.track_value]; exact v))
    have b := a.track_end l hw
    rw [e] at b
    exact m (in_phase l (u _ (b.symm ▸ a.target.bij.mapsTo hw)))
  rw [a.track_deriv,mul_left_cancel₀ a.nonzero (a.tail_deriv.trans a.derivative),
    norm_mul,norm_pow] at d
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) r 2)
    (norm_nonneg (dyn c j)),
    mul_le_mul_of_nonneg_left d (mul_nonneg (sq_nonneg k) (sq_nonneg ‖dyn c n‖))]

end Phase

end
end MandelbrotArea.Periods.ReturnJet
