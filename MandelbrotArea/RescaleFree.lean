module

public import MandelbrotArea.RescaleCritical
public import MandelbrotArea.CuspMultiplier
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
# Uniform clearance near the critical value
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve.Clearance

/-- A disk missing all earlier zeros clears the earlier critical values. -/
public lemma earlier_clear (s : c ∉ attracting) (p : 0 < r)
    (u : ∀ y, Earlier c n y → 10^126*r^2 ≤ dist y c) (v : i < n) :
    32*r ≤ ‖critical i c‖ := by
  have w : Outside c n (1/2) := by
    intro H _ w m z
    apply s
    rw [← components_cover,← z]
    apply mem_iUnion.mpr
    refine ⟨H,?_⟩
    rw [← Dirichlet.image]
    exact ⟨w,mem_ball_zero_iff.mpr (by linarith only [m]),rfl⟩
  obtain ⟨y,e,h⟩ := earlier w (by norm_num) le_rfl v
  by_contra! f
  linarith only [u y e,h,pow_lt_pow_left₀ f (norm_nonneg _) (by decide : 2 ≠ 0),
    sq_pos_of_pos p]

/-- A small terminal value near the critical value produces a nearby
preimage of zero if the earlier critical values stay away. -/
public lemma nearby_zero (p : 0 < r) (a : dist x c ≤ r^2)
    (z : (quad c)^[i] x = y) (b : ‖y‖ < r)
    (h : ∀ m ≤ i, 32*r ≤ ‖critical m c‖) :
    ∃ u, (quad c)^[i] u = 0 ∧ dist u c ≤ 2*r^2 := by
  have t : ∀ m ≤ i, 16*r ≤ dist (critical m c) y := by
    intro m e
    have d := dist_triangle (critical m c) y 0
    rw [dist_zero_right,dist_zero_right] at d
    linarith only [p,h m e,b,d]
  obtain ⟨g,l,o⟩ := land (by positivity : 0 < 16*r) z (fun m e ↦ t m e.le)
  have j : ‖deriv g 0‖ ≤ 4*r^2 := by
    by_contra! k
    have w : c ∈ ball (g 0) (‖deriv g 0‖/4) := by
      rw [mem_ball,o,dist_comm]
      linarith only [a,k]
    obtain ⟨v,m,e⟩ := koebe_quarter l.ana l.inj w
    have d := t i le_rfl
    have f := l.solves v m
    rw [e,← critical_eq] at f
    rw [f,dist_eq_norm,add_sub_cancel_left,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (by positivity)] at d
    exact d.not_gt (mul_lt_of_lt_one_right (by positivity) (mem_ball_zero_iff.mp m))
  let v := -y/((16*r:ℝ):ℂ)
  have f : 8*dist v 0 < 1 := by
    unfold v
    rw [dist_zero_right,norm_div,norm_neg,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [p,b]
  have e : v ∈ disk := mem_ball.mpr (by linarith only [f])
  refine ⟨g v,?_,?_⟩
  · rw [l.solves v e]
    unfold v
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity)),add_neg_cancel]
  have d := (physical_growth l.ana l.inj f).1
  rw [o] at d
  linarith only [dist_triangle (g v) x c,a,d,j,
    mul_le_mul_of_nonneg_right f.le (norm_nonneg (deriv g 0))]

/-- Clearance is robust on the whole small disk at the critical value. -/
public theorem disk_clear (s : c ∉ attracting) (p : 0 < r)
    (u : ∀ y, Earlier c n y → 10^126*r^2 ≤ dist y c)
    (a : dist x c ≤ r^2) (v : i < n) :
    r ≤ ‖(quad c)^[i] x‖ := by
  by_contra! b
  obtain ⟨y,j,t⟩ := nearby_zero p a rfl b (fun _ m ↦ earlier_clear s p u (m.trans_lt v))
  linarith only [t,u y ⟨i,v,j⟩,sq_pos_of_pos p]

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
