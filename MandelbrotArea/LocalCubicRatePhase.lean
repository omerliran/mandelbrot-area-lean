module

public import MandelbrotArea.LocalCubicRateInner
public import MandelbrotArea.PhysicalGrowth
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
# The same phase of a sufficiently late return is attained much earlier
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Rate
variable {θ : ℝ} {g : ℂ → ℂ}

open Surgery Surgery.Capture
variable {p : ℂ} {U : Set ℂ} {f : ℂ → ℂ}

public lemma omits (a : AnalyticOnNhd ℂ f (ball 0 r)) (u : InjOn f (ball 0 r))
    (w : ∀ t ∈ ball 0 r, f t ≠ 0) (b : 16*‖z‖ < r) :
    dist (f z) (f 0) ≤ ‖f 0‖/2 := by
  have h := (physical_growth a u (by rw [dist_zero_right]; linarith only [b,norm_nonneg z] :
    8*dist z 0 < r)).1
  have k : r * ‖deriv f 0‖ / 4 ≤ ‖f 0‖ := by
    by_contra! t
    obtain ⟨x,v,e⟩ := koebe_quarter' a u (show (0:ℂ) ∈ ball (f 0) (r*‖deriv f 0‖/4) by
      rwa [mem_ball,dist_zero_left])
    exact w _ v e
  rw [dist_zero_right] at h
  linarith only [h,k,mul_le_mul_of_nonneg_right b.le (norm_nonneg (deriv f 0))]

public lemma phase (a : Large c p n g U) (b : 0 < ‖mulAt c p (n+1)‖)
    (j : i ≤ n) (t : 512*‖mulAt c p (n+1)‖^k < ‖mulAt c p (n+1)‖) :
    dist ((quad c)^[(n+1)*k+i] 0) ((quad c)^[i] p) ≤ ‖(quad c)^[i] p‖/2 := by
  have v : 2*‖mulAt c p (n+1)‖^k < 1 := by
    linarith only [t,a.phase.multiplier_lt]
  obtain ⟨z,_,h,e⟩ := a.coordinate v
  have d := div_pos b (show (0:ℝ) < 16 by norm_num)
  obtain ⟨f,w,y⟩ := phase_inner a (by linarith only : 16*(‖mulAt c p (n+1)‖/16) ≤ _) d _ j
  have u := omits (z:=z) f w y (by linarith only [t,h])
  rw [comp_apply,comp_apply,e,a.at_zero,← iterate_add_apply,Nat.add_comm i] at u
  exact u

public theorem repeat_phase (a : Large c p n g U) (b : 0 < ‖mulAt c p (n+1)‖)
    (j : i ≤ n) (v : k ≤ m) (t : 512*‖mulAt c p (n+1)‖^k < ‖mulAt c p (n+1)‖) :
    ‖(quad c)^[(n+1)*k+i] 0‖ ≤ 3*‖(quad c)^[(n+1)*m+i] 0‖ := by
  have e : 512*‖mulAt c p (n+1)‖^m < ‖mulAt c p (n+1)‖ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one b.le a.phase.multiplier_lt.le v)
      (by norm_num)).trans_lt t
  have u := phase a b j t
  have w := phase a b j e
  rw [dist_eq_norm] at u w
  rw [norm_sub_rev] at w
  linarith only [u,w,norm_sub_norm_le ((quad c)^[(n+1)*k+i] 0) ((quad c)^[i] p),
    norm_sub_norm_le ((quad c)^[i] p) ((quad c)^[(n+1)*m+i] 0)]

end Rate

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
