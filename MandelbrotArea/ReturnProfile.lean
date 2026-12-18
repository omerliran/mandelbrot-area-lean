module

public import MandelbrotArea.ReturnOffset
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
import Ray.Schwarz.SchwarzPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A bound for the normalized return in the entire multiplier disk

Quantities from the source and target charts combine into the single
derivative ratio of the intermediate univalent map. The estimate
grows quadratically in the reciprocal distance to the boundary.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

variable {s r : ℝ}

@[expose] public def profile (r : ℝ) := (1/(1-r)^2 - (1-r)^2)/4

public lemma profile_mono (h : s ≤ r) (l : r < 1) : profile s ≤ profile r := by
  have p := sub_pos.mpr l
  have t := pow_le_pow_left₀ p.le (sub_le_sub_left h 1) 2
  exact div_le_div_of_nonneg_right
    (sub_le_sub (one_div_le_one_div_of_le (by positivity) t) t) (by norm_num)

private lemma transform (l : s < 1) (b : 0 ≤ r) (t : r < 1) (e : (2-s)*r ≤ s) :
    2*r*(1+r^2)/(1-r^2)^2 ≤ profile s := by
  have p := sub_pos.mpr t
  have q : 0 < 1+r := by positivity
  have v : 1-s ≤ (1-r)/(1+r) := (le_div_iff₀ q).mpr (by linarith)
  have y := sub_pos.mpr l
  have h := pow_le_pow_left₀ y.le v 2
  have j := one_div_le_one_div_of_le (sq_pos_of_pos y) h
  calc
    _ = (1/((1-r)/(1+r))^2 - ((1-r)/(1+r))^2)/4 := by
      rw [show 1-r^2 = (1-r)*(1+r) by ring]
      field_simp
      ring
    _ ≤ profile s := div_le_div_of_nonneg_right (sub_le_sub j h) (by norm_num)

public theorem Pull.profile_bound {φ ψ : ℂ → ℂ} (h : Pull c p n U V φ ψ w) (l : s < 1)
    (t : 2*‖w‖ ≤ s*(1+‖w‖^2)) : ‖J n c‖ ≤ profile s := by
  obtain ⟨f,a,m,e,j⟩ := h.transition
  have v := mem_ball_zero_iff.mp (m Charts.center_mem)
  have d := (a.contDiffOn isOpen_ball.uniqueDiffOn).norm_deriv_le_div_of_mapsTo_unit_ball
    (m.mono_right ball_subset_closedBall) (show ‖(0:ℂ)‖ < 1 by simp)
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,div_one] at d
  have u := Univalent.derivative_upper h.toCharts.tail_analytic h.toCharts.tail_inj
    (mem_ball_zero_iff.mp (disk_square (m Charts.center_mem)))
  rw [norm_pow] at u
  have b := congrArg norm (h.chain a m j)
  rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_two] at b
  have g : 0 < ‖deriv (tailChart c n U ψ) 0‖ := norm_pos_iff.mpr
    (h.toCharts.tail_inj.deriv_ne_zero isOpen_ball Charts.center_mem
      (h.toCharts.tail_analytic _ Charts.center_mem))
  apply le_trans _ (transform l (norm_nonneg _) v (sharp_offset a m h.inside e t))
  apply le_of_mul_le_mul_right _ g
  rw [b]
  have q : 0 < 1-‖f 0‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) v (by decide))
  apply (mul_le_mul u (mul_le_mul_of_nonneg_left d (by positivity))
    (by positivity) (by positivity)).trans_eq
  field_simp

public theorem Phase.profile_bound (h : Phase c p n) :
    ‖J n c‖ ≤ profile ‖mulAt c p (n+1)‖ := by
  have r := sub_pos.mpr h.multiplier_lt
  have t : ContinuousAt profile ‖mulAt c p (n+1)‖ := by
    unfold profile
    fun_prop (disch := positivity)
  have u := near_one ‖mulAt c p (n+1)‖
  apply ge_of_tendsto (t.tendsto.comp u)
  filter_upwards [self_mem_nhdsWithin,u.eventually (gt_mem_nhds h.multiplier_lt)] with k hk small
  obtain ⟨U,V,φ,ψ,w,d,b⟩ := h.almost hk small
  exact d.profile_bound small b

public theorem multiplier_profile (a : ↑centers) (v : z ∈ disk) :
    ‖J (index a) ((inverseBranch a).g z)‖ ≤ profile ‖z‖ := by
  obtain ⟨h,e⟩ := (inverseBranch a).multiplier v
  obtain ⟨p,b,d,t⟩ := critical_phase h
  have s := Phase.profile_bound ⟨NeutralCycle.layer_graph a v,b,d⟩
  rwa [t,mulAt,e] at s

end
end MandelbrotArea.Periods.ReturnJet
