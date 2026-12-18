module

public import MandelbrotArea.RescaleCrowdIterate
public import MandelbrotArea.RescaleBarrierSize
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# A return bound near an earlier precritical point
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Crowd
open Ramified.Landing.FullPull.Gap ClusterPath
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

public lemma antipodes (a : AnalyticOnNhd ℂ f (ball y (2*d))) (p : 0 < d)
    (e : f y = 0) (u : ∀ t ∈ ball y (2*d), f t ≠ v) (w : ∀ t ∈ ball y (2*d), f t ≠ -v)
    (m : x ∈ ball y d) : ‖f x‖ ≤ (2*Punctures.cost 2 1+1)*‖v‖/d * dist x y := by
  have S : Core y (2*d) d d 2 := ⟨p,by linarith,by linarith⟩
  have t := u y (mem_ball_self (by positivity))
  rw [e] at t
  have h : -v-v ≠ 0 := fun j ↦ t (by linear_combination (1/2:ℂ) * j)
  have N : ‖-v-v‖ = 2*‖v‖ := by
    rw [show -v-v = -(2*v) by ring,norm_neg,norm_mul,Complex.norm_ofNat]
  have W : MapsTo f (ball y d) (closedBall (f y) ((2*Punctures.cost 2 1+1)*‖v‖)) := by
    intro z g
    have j := (carry (f:=fun t ↦ f t-v) (g:=fun _ ↦ -v-v)
      S (mem_closedBall_self p.le) (ball_subset_closedBall g) le_rfl
      (a.fun_sub analyticOnNhd_const) analyticOnNhd_const
      (fun t b ↦ sub_ne_zero.mpr (u t b)) (fun _ _ ↦ h)
      (fun t b E ↦ w t b (sub_left_inj.mp E))).upper
    rw [e,zero_sub,norm_neg,N,one_mul] at j
    rw [mem_closedBall,e,dist_zero_right]
    linarith only [j (by linarith only [norm_nonneg v]),norm_sub_norm_le (f z) v]
  have L := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (a.mono (ball_subset_ball (by linarith : d ≤ 2*d))).differentiableOn W m
  rwa [e,dist_zero_right] at L

public lemma below (s : c ∉ attracting) (p : 0 < d) (g : 0 < R)
    (h : ∀ t ∈ ball y (2*d), ‖(quad c)^[m] t‖ ≤ R)
    (l : i ≤ m) (z : (quad c)^[i] y = 0) (u : dist x y < d) :
    ‖(quad c)^[i] x‖ ≤ (2*Punctures.cost 2 1+1)*(2*R)/d * dist x y := by
  obtain ⟨v,b,e⟩ := PhaseHull.no_disk s g (m-i)
  have L (t) (w : t ∈ ball y (2*d)) : ‖(quad c)^[m-i] ((quad c)^[i] t)‖ ≤ R := by
    rw [← iterate_add_apply,Nat.sub_add_cancel l];exact h _ w
  have A := antipodes ((iterate_entire c i).mono (subset_univ _)) p z
    (v:=v) (fun t w a ↦ e.not_ge (by rw [← a];exact L _ w))
    (fun t w a ↦ e.not_ge (by rw [← PhaseHull.signs,← a]; exact L _ w)) (mem_ball.mpr u)
  apply A.trans
  have o := Punctures.cost_one le_rfl 2
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b.le (by positivity)) p.le)
    dist_nonneg

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
