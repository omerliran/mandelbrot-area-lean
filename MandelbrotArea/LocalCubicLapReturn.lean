module

public import MandelbrotArea.LocalCubicLapFixed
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
# Critical orbit comparisons at positive multiples of an attracting period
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

/-- The last track of a lap may hit zero elsewhere in the disk.
Its displacement is controlled by the return coordinate instead. -/
public lemma last (h : Pull c p n U V φ ψ w) (v : 512*‖w‖ ≤ 1)
    (t : ‖z‖ ≤ 3*‖w‖^2) :
    dist (ψ z) (critical n c) ≤ 72*‖w‖*‖critical n c‖ := by
  have b : 8*dist z 0 < 1 := by
    rw [dist_zero_right]
    linarith only [t,pow_le_pow_left₀ (norm_nonneg w)
      (show ‖w‖ ≤ 1/512 by linarith only [v]) 2]
  have u := (physical_growth h.target.analytic h.target.bij.injOn b).1
  rw [h.toCharts.value,dist_zero_right] at u
  have y := mul_le_mul (mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ 2 by norm_num))
    (radius h v) (norm_nonneg (deriv ψ 0)) (by positivity)
  linarith only [u,y,mul_le_mul_of_nonneg_left h.return_lower (norm_nonneg w)]

/-- Each phase of the critical orbit stays within half of its
initial distance from the critical point, through every lap. -/
public theorem close (a : Phase c p n) (v : 512*‖mulAt c p (n+1)‖ ≤ 1)
    (k : ℕ) (y : i ≤ n) :
    dist (critical (i+k*(n+1)) c) (critical i c) ≤ ‖critical i c‖/2 := by
  obtain ⟨U,V,φ,ψ,w,h,d⟩ := a.small
  obtain ⟨z,l,t,b⟩ := laps h k
  have u : 512*‖w‖ ≤ 1 := by linarith only [d,v]
  rw [b]
  rcases y.eq_or_lt with rfl|j
  · have e := h.toCharts.track_end (le_refl i) l
    rw [Nat.sub_self,iterate_zero_apply] at e
    rw [e]
    exact (last h u t).trans (by
      linarith only [mul_le_mul_of_nonneg_right u (norm_nonneg (critical i c)),
        norm_nonneg (critical i c)])
  have e : 16*‖z‖ < 1 := by
    linarith only [t,pow_le_pow_left₀ (norm_nonneg w)
      (show ‖w‖ ≤ 1/512 by linarith only [u]) 2]
  have g := omits (h.toCharts.track_analytic i) (h.toCharts.track_inj j.le)
    (fun _ m ↦ h.toCharts.track_nonzero j m) e
  rwa [h.toCharts.track_value] at g

public theorem first (a : Phase c p n) (v : 512*‖mulAt c p (n+1)‖ ≤ 1)
    (k : ℕ) (y : i ≤ n) :
    ‖critical i c‖ ≤ 2*‖critical (i+k*(n+1)) c‖ := by
  have u := close a v k y
  rw [dist_comm,dist_eq_norm] at u
  linarith only [u,norm_sub_norm_le (critical i c) (critical (i+k*(n+1)) c)]

end Laps

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
