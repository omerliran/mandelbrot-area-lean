module

public import MandelbrotArea.BasinGrowth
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
# An all-period multiplier bound for the normalized return

For any exact attracting cycle with multiplier λ, the normalized
return J satisfies (1−|λ|)^4 |J| ≤ |λ|. The argument works directly
at each parameter. In particular the estimate includes λ = 0.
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

public lemma height :
    (1-‖w‖)^8*‖J n c‖ ≤ 2*‖w‖*(1+‖w‖^2)^2 := by
  rw [J,H,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  apply (mul_le_mul_iff_left₀ h.source_radius).mp
  have t := mul_le_mul h.critical_estimate h.dynamic_estimate
    (by positivity) (by positivity)
  linarith

public lemma scaled {s : ℝ} (l : s < 1) (m : 2*‖w‖ ≤ s*(1+‖w‖^2)) :
    (1-s)^4 * ‖J n c‖ ≤ s := by
  have b : 0 < 1+‖w‖^2 := by positivity
  have t := le_of_mul_le_mul_right (show (0:ℝ)*(1+‖w‖^2) ≤ s*(1+‖w‖^2) by
    linarith [norm_nonneg w]) b
  have a : (1-s)*(1+‖w‖^2) ≤ (1-‖w‖)^2 := by linarith
  have u := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr l.le) b.le) a 4
  rw [mul_pow,← pow_mul] at u
  apply (mul_le_mul_iff_left₀ (pow_pos b 4)).mp
  calc
    _ = (1-s)^4*(1+‖w‖^2)^4 * ‖J n c‖ := by ring
    _ ≤ (1-‖w‖)^8 * ‖J n c‖ := mul_le_mul_of_nonneg_right u (norm_nonneg _)
    _ ≤ 2*‖w‖*(1+‖w‖^2)^2 := h.height
    _ ≤ s*(1+‖w‖^2)^3 := by
      convert mul_le_mul_of_nonneg_right m (sq_nonneg (1+‖w‖^2)) using 1
      ring
    _ ≤ s*(1+‖w‖^2)^4 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by nlinarith : 1 ≤ 1+‖w‖^2) (by decide)) t

end Pull

public theorem Phase.height (h : Phase c p n) :
    (1-‖mulAt c p (n+1)‖)^4 * ‖J n c‖ ≤ ‖mulAt c p (n+1)‖ := by
  let r := ‖mulAt c p (n+1)‖
  have t : Tendsto (fun k : ℝ ↦ k*r) (𝓝[>] 1) (𝓝 r) := by
    have v : Tendsto (fun k : ℝ ↦ k*r) (𝓝 (1:ℝ)) (𝓝 (1*r)) :=
      (show ContinuousAt (fun k : ℝ ↦ k*r) 1 by fun_prop).tendsto
    rw [one_mul] at v
    exact v.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto (((tendsto_const_nhds (x := (1:ℝ)) (f := 𝓝[>] (1:ℝ))).sub t).pow 4
    |>.mul_const ‖J n c‖) t
  filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds h.multiplier_lt)] with k hk small
  obtain ⟨U,V,φ,ψ,w,d,b⟩ := h.almost hk small
  exact d.scaled small b

public theorem height_bound (l : c ∈ layer (n+1)) (h : Attracts c p (n+1)) :
    (1-‖mulAt c p (n+1)‖)^4 * ‖J n c‖ ≤ ‖mulAt c p (n+1)‖ := by
  obtain ⟨y,a,d,t⟩ := critical_phase h
  rw [← t]
  exact Phase.height ⟨l,a,d⟩

public theorem whole_disk (a : ↑centers) (t : z ∈ disk) :
    (1-‖z‖)^4 * ‖J (index a) ((inverseBranch a).g z)‖ ≤ ‖z‖ := by
  obtain ⟨h,e⟩ := (inverseBranch a).multiplier t
  have l := height_bound (NeutralCycle.layer_graph a t) h
  rwa [mulAt,e] at l

end
end MandelbrotArea.Periods.ReturnJet
