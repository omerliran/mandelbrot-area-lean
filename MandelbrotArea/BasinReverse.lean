module

public import MandelbrotArea.BasinOffset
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
# A reverse height bound

Compare the derivative in each chart with its value at the origin.
The common fixed point relates them by the actual multiplier.
No division by the multiplier is needed.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

namespace Pull
variable {φ ψ : ℂ → ℂ} (h : Pull c p n U V φ ψ w)
include h

public lemma back_comparison :
    ‖mulAt c p (n+1)‖*(1-‖w‖)^4 ≤
      2*‖w‖*(1+‖w‖^2)*‖dyn c n‖*‖deriv φ 0‖ := by
  have r := mem_ball_zero_iff.mp h.inside
  have v := mem_ball_zero_iff.mp (disk_square h.inside)
  have a := (Univalent.recentered h.source.analytic h.source.bij.injOn r).2
  have b := (le_div_iff₀ (pow_pos (sub_pos.mpr v) 3)).mp
    (Univalent.derivative_upper h.target.analytic h.target.bij.injOn v)
  rw [norm_pow,h.toCharts.derivative,norm_mul,norm_pow] at b
  have t := congrArg norm h.tangent
  rw [norm_mul,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at t
  have l := mul_le_mul_of_nonneg_left a
    (mul_nonneg (norm_nonneg (mulAt c p (n+1))) (pow_nonneg (sub_nonneg.mpr r.le) 3))
  apply (mul_le_mul_iff_left₀ h.source_radius).mp
  have k : ‖mulAt c p (n+1)‖*(1-‖w‖)^4*‖deriv φ 0‖ ≤
      ‖mulAt c p (n+1)‖*‖deriv φ w‖*(1-‖w‖^2)^3 := by linarith
  rw [t] at k
  linarith [mul_le_mul_of_nonneg_left b (norm_nonneg w)]

public lemma limiting {s : ℝ} (l : s < 1) (m : 2*‖w‖ ≤ s*(1+‖w‖^2)) :
    ‖mulAt c p (n+1)‖*(1-s)^2*(1+‖w‖^2) ≤ 2*‖w‖*‖dyn c n‖*‖deriv φ 0‖ := by
  have a : (1-s)*(1+‖w‖^2) ≤ (1-‖w‖)^2 := by linarith
  have u := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr l.le) (by positivity)) a 2
  apply (mul_le_mul_iff_left₀ (show 0 < 1+‖w‖^2 by positivity)).mp
  linarith [h.back_comparison,mul_le_mul_of_nonneg_left u (norm_nonneg (mulAt c p (n+1)))]

public lemma back_scaled {s : ℝ} (l : s < 1) (m : 2*‖w‖ ≤ s*(1+‖w‖^2)) :
    ‖mulAt c p (n+1)‖*(1-s)^2 ≤ 6*‖J n c‖ := by
  rw [J,H,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith [h.limiting l m,mul_le_mul_of_nonneg_right h.return_lower (norm_nonneg (dyn c n)),
    mul_nonneg (mul_nonneg (norm_nonneg (mulAt c p (n+1))) (sq_nonneg (1-s))) (sq_nonneg ‖w‖)]

end Pull

public lemma near_one (r : ℝ) : Tendsto (fun k : ℝ ↦ k*r) (𝓝[>] 1) (𝓝 r) := by
  have v : Tendsto (fun k : ℝ ↦ k*r) (𝓝 (1:ℝ)) (𝓝 (1*r)) :=
    (show ContinuousAt (fun k : ℝ ↦ k*r) 1 by fun_prop).tendsto
  rw [one_mul] at v
  exact v.mono_left nhdsWithin_le_nhds

public theorem Phase.reverse (h : Phase c p n) :
    ‖mulAt c p (n+1)‖*(1-‖mulAt c p (n+1)‖)^2 ≤ 6*‖J n c‖ := by
  have t := near_one ‖mulAt c p (n+1)‖
  have d : Tendsto (fun k : ℝ ↦ 1-k*‖mulAt c p (n+1)‖)
      (𝓝[>] 1) (𝓝 (1-‖mulAt c p (n+1)‖)) := tendsto_const_nhds.sub t
  apply le_of_tendsto ((d.pow 2).const_mul ‖mulAt c p (n+1)‖)
  filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds h.multiplier_lt)] with k hk small
  obtain ⟨U,V,φ,ψ,w,a,b⟩ := h.almost hk small
  exact a.back_scaled small b

public theorem two_sided (a : ↑centers) (t : z ∈ disk) :
    ‖z‖*(1-‖z‖)^2 ≤ 6*‖J (index a) ((inverseBranch a).g z)‖ ∧
    (1-‖z‖)^4*‖J (index a) ((inverseBranch a).g z)‖ ≤ ‖z‖ := by
  refine ⟨?_,whole_disk a t⟩
  obtain ⟨h,e⟩ := (inverseBranch a).multiplier t
  obtain ⟨y,u,v,r⟩ := critical_phase h
  have m := Phase.reverse ⟨NeutralCycle.layer_graph a t,u,v⟩
  rwa [r,mulAt,e] at m

end
end MandelbrotArea.Periods.ReturnJet
