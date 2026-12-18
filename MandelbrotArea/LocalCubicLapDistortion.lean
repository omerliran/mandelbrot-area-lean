module

public import MandelbrotArea.LocalCubicLapTransport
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
# A derivative ratio independent of the number of laps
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

public lemma pull_bound (h : Phase c p n) (a : Pull c p n U V φ ψ w)
    (b : w ≠ 0) (i k : ℕ) :
    (1-‖w‖)^4*‖dyn c (i+k*(n+1))‖ ≤
      (1+‖w‖)^4*(‖mulAt c p (n+1)‖^k*‖dyn c i‖) ∧
    (1-‖w‖)^4*(‖mulAt c p (n+1)‖^k*‖dyn c i‖) ≤
      (1+‖w‖)^4*‖dyn c (i+k*(n+1))‖ := by
  obtain ⟨g,u,e,t,y⟩ := chart a b
  have d (j : ℕ) : AnalyticOnNhd ℂ ((quad c)^[j] ∘ g) disk :=
    fun _ x ↦ (iterate_entire _ _ _ (mem_univ _)).comp (u _ x)
  have r := transport (d _) (d _) (y _) (y _) (mem_ball_zero_iff.mp a.inside)
    (chart_weight h u e i k) (by positivity)
  have j (m : ℕ) : ‖deriv ((quad c)^[m] ∘ g) w‖ = ‖dyn c m‖ * ‖deriv g w‖ := by
    rw [deriv_comp _ (state _ _ _).2.differentiableAt (u _ a.inside).differentiableAt,
      t,(state _ _ _).2.deriv,norm_mul]
    rfl
  rw [j,j] at r
  have m : InjOn g disk := y 0
  have l := norm_pos_iff.mpr (m.deriv_ne_zero isOpen_ball a.inside (u _ a.inside))
  constructor
  · apply le_of_mul_le_mul_right _ l
    simpa only [mul_assoc] using r.1
  apply le_of_mul_le_mul_right _ l
  simpa only [mul_assoc] using r.2

private lemma improve {s : ℝ} (l : s < 1) (d : 2*r ≤ s*(1+r^2))
    (a : 0 ≤ A) (p : 0 ≤ B) (h : (1-r)^4*A ≤ (1+r)^4*B) :
    (1-s)^2*A ≤ (1+s)^2*B := by
  have v : 0 < 1+r^2 := by positivity
  apply le_of_mul_le_mul_left _ (pow_pos v 2)
  have x := pow_le_pow_left₀ (mul_nonneg v.le (sub_nonneg.mpr l.le))
    (show (1+r^2)*(1-s) ≤ (1-r)^2 by linarith only [d]) 2
  have y := pow_le_pow_left₀ (sq_nonneg _)
    (show (1+r)^2 ≤ (1+r^2)*(1+s) by linarith only [d]) 2
  linarith only [h,mul_le_mul_of_nonneg_right x a,mul_le_mul_of_nonneg_right y p]

public lemma passage (a : Phase c p n) (u : 0 < ‖mulAt c p (n+1)‖)
    (b : 0 ≤ A) (d : 0 ≤ B)
    (g : ∀ {U V φ ψ w}, Pull c p n U V φ ψ w → w ≠ 0 →
      (1-‖w‖)^4*A ≤ (1+‖w‖)^4*B) :
    (1-‖mulAt c p (n+1)‖)^2*A ≤ (1+‖mulAt c p (n+1)‖)^2*B := by
  have t := near_one ‖mulAt c p (n+1)‖
  have o := tendsto_const_nhds (x:=(1:ℝ)) (f:=𝓝[>] (1:ℝ))
  apply le_of_tendsto_of_tendsto (((o.sub t).pow 2).mul_const A)
    (((o.add t).pow 2).mul_const B)
  filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds a.multiplier_lt)] with x l e
  obtain ⟨U,V,φ,ψ,w,y,z⟩ := a.almost l e
  have v : w ≠ 0 := by
    intro j
    have m := y.coordinate_lower
    rw [j,norm_zero] at m
    norm_num at m
    exact norm_pos_iff.mp u m
  exact improve e z b d (g y v)

public lemma zero_lap (h : Phase c p n) (u : ‖mulAt c p (n+1)‖ = 0)
    (l : n+1 ≤ m) : dyn c m = 0 := by
  have t := h.height
  rw [u,sub_zero,one_pow,one_mul] at t
  have e : dyn c (n+1) = J n c := by rw [dyn_succ,J,H,mul_assoc]
  rw [chain_rule l,e,norm_le_zero_iff.mp t,mul_zero]

/-- Inserting complete laps at any time costs just the multiplier
power and a single distortion factor independent of both indices. -/
public theorem distortion (h : Phase c p n) (i k : ℕ) :
    (1-‖mulAt c p (n+1)‖)^2*‖dyn c (i+k*(n+1))‖ ≤
      (1+‖mulAt c p (n+1)‖)^2*(‖mulAt c p (n+1)‖^k*‖dyn c i‖) ∧
    (1-‖mulAt c p (n+1)‖)^2*(‖mulAt c p (n+1)‖^k*‖dyn c i‖) ≤
      (1+‖mulAt c p (n+1)‖)^2*‖dyn c (i+k*(n+1))‖ := by
  rcases (norm_nonneg (mulAt c p (n+1))).eq_or_lt with b|b
  · rcases Nat.eq_zero_or_pos k with rfl|l
    · simp [← b]
    have y : n+1 ≤ i+k*(n+1) :=
      (Nat.le_mul_of_pos_left _ l).trans (Nat.le_add_left _ _)
    simp [zero_lap h b.symm y,← b,l.ne']
  exact ⟨passage h b (by positivity) (by positivity)
    (fun t y ↦ (pull_bound h t y i k).1),
    passage h b (by positivity) (by positivity) (fun t y ↦ (pull_bound h t y i k).2)⟩

end Laps

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
