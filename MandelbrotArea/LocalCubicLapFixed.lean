module

public import MandelbrotArea.LocalCubicRateDelayed
public import MandelbrotArea.BasinOffset
public import MandelbrotArea.SurgeryCircuitLift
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
import Ray.Schwarz.SchwarzPick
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
# A uniform bound in the squared coordinate of every return
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Laps
open Rate ReturnJet
variable {p w : ℂ} {U V : Set ℂ} {φ ψ f g : ℂ → ℂ}

open scoped ComplexConjugate

/-- A disk self-map with interior fixed point moves zero by at most
three times the modulus of the fixed point. -/
public lemma move (a : AnalyticOnNhd ℂ f disk) (t : MapsTo f disk disk)
    (b : x ∈ disk) (v : f x = x) : ‖f 0‖ ≤ 3*‖x‖ := by
  have h := (a.contDiffOn isOpen_ball.uniqueDiffOn).dist_le_mul_mobius_of_mapsTo_unit_ball
    (t.mono_right ball_subset_closedBall) (mem_ball_zero_iff.mp b)
    (show ‖(0:ℂ)‖ < 1 by simp)
  rw [v,mobius_zero] at h
  have e := norm_sub_le (1:ℂ) (conj x * f 0)
  rw [norm_one,norm_mul,RCLike.norm_conj] at e
  have u : ‖1-conj x * f 0‖ ≤ 2 := by
    linarith only [e,(mul_le_of_le_one_right (norm_nonneg x)
      (mem_ball_zero_iff.mp (t Charts.center_mem)).le).trans (mem_ball_zero_iff.mp b).le]
  have r := norm_sub_norm_le (f 0) x
  rw [norm_sub_rev] at r
  linarith only [h,r,mul_le_mul_of_nonneg_right u (norm_nonneg x)]

/-- The same radius works for all laps, even the first. -/
public lemma laps (h : Pull c p n U V φ ψ w) (k : ℕ) :
    ∃ z ∈ disk, ‖z‖ ≤ 3*‖w‖^2 ∧
      ∀ i, critical (i+k*(n+1)) c = track c n U ψ i z := by
  obtain ⟨f,a,t,v,j⟩ := Surgery.Circuit.lift h k
  have b := move a t (disk_square h.inside) v
  rw [norm_pow] at b
  refine ⟨f 0,t Charts.center_mem,b,fun i ↦ ?_⟩
  rw [← h.toCharts.track_value (i+k*(n+1)),track,comp_apply,iterate_add_apply,j _ Charts.center_mem]
  rfl

public lemma radius (h : Pull c p n U V φ ψ w) (v : 512*‖w‖ ≤ 1) :
    ‖deriv ψ 0‖ ≤ 2*‖deriv φ 0‖ := by
  have a : 3/4 ≤ (1-‖w‖)^4 :=
    (by norm_num : (3:ℝ)/4 ≤ (511/512)^4).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [v]) 4)
  have b : (1+‖w‖^2)^2 ≤ 3/2 := by
    have u := pow_le_pow_left₀ (norm_nonneg w) (show ‖w‖ ≤ 1/512 by linarith only [v]) 2
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖w‖^2)
      (add_le_add_right u 1) 2).trans (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right a (norm_nonneg (deriv ψ 0)),
    h.target_estimate,mul_le_mul_of_nonneg_right b (norm_nonneg (deriv φ 0))]

end Laps

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
