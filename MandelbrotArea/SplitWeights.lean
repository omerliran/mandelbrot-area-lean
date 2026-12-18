module

public import MandelbrotArea.OrbitSlope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Cancellation of the inverse branch scale in the two suborbits
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {f : ℂ → ℂ} {S : Set ℂ}

variable {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

variable {w : ℝ}
variable (a : Controlled c i f g v R (1/16) σ α C w)
    (s : InfiniteReturns c) (o : n = i+(j+1)) (d : R = 2*‖critical n c‖)
    (x₀ : (quad c)^[n-i] c ∈ g '' ball 0 (1/64))

namespace Controlled
include a s o d x₀

public lemma ratio_weight :
    w * (‖dyn c (j+1)‖ / ‖dyn c (n+1)‖) ≤ 2097152 ∧
    w * (‖dyn c (n+1)‖ / ‖dyn c (j+1)‖) ≤ 262144 := by
  have y := norm_pos_iff.mpr (s.no_center n)
  have r : 0 < R := by rw [d]; positivity
  obtain ⟨p,q⟩ := a.toVisit.split_slope o d x₀
  have b := a.pos.le
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr (s.nonzero _)),
    div_le_iff₀ (norm_pos_iff.mpr (s.nonzero _))]
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos r)
    linarith only [mul_le_mul_of_nonneg_left p b,
      mul_le_mul_of_nonneg_left a.depth_upper (norm_nonneg (dyn c (n+1)))]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos r)
  have l : w*R^2 ≤ 64 * ‖deriv g 0‖ := by linarith only [a.depth_lower]
  linarith only [q,
    mul_le_mul_of_nonneg_left l (norm_nonneg (dyn c (n+1)))]

omit a s d in
public lemma prefix_point :
    ∃ z, ‖z‖ ≤ 1/64 ∧ dist (g z) c = ‖critical j c‖^2 := by
  obtain ⟨z,l,m⟩ := x₀
  refine ⟨z,(mem_ball_zero_iff.mp l).le,?_⟩
  rw [m,o,Nat.add_sub_cancel_left,iterate_succ_apply',← critical_eq,quad,dist_eq_norm,
    add_sub_cancel_right,norm_pow]

public lemma orbit_weight :
    w^2 * (‖critical j c‖^2 / ‖critical n c‖^2) ≤ 1610612736 := by
  obtain ⟨z,l,m⟩ := prefix_point o x₀
  have u := short_growth a.chart.source.ana a.chart.source.inj l
  have y : w * ‖critical j c‖^2 ≤ 3 * ‖deriv g 0‖ := by
    rw [← m]
    linarith only [a.relative,mul_le_mul_of_nonneg_left (dist_triangle (g z) (g 0) c) a.pos.le,
      mul_le_mul_of_nonneg_right a.small (dist_nonneg (x:=g z) (y:=g 0)),u,
      a.toVisit.origin_pos]
  have b := norm_pos_iff.mpr (s.no_center n)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have t := a.depth_upper
  rw [d] at t
  linarith only [t,mul_le_mul_of_nonneg_left y a.pos.le]

omit s in
/-- At a rim encounter the inverse derivative of the earlier segment
is large enough to pay for the change of scale. -/
public lemma rim_slope (h : 1/2 ≤ ‖v‖) :
    24 * ‖critical n c‖^2 * ‖dyn c (j+1)‖ ≤ ‖critical j c‖^2 * ‖dyn c (n+1)‖ := by
  obtain ⟨z,l,m⟩ := prefix_point o x₀
  have u := short_growth a.chart.source.ana a.chart.source.inj l
  have t := Univalent.lower a.chart.source.ana a.chart.source.inj a.toVisit.rim
  rw [a.here,← dist_eq_norm,dist_comm] at t
  have b : 3 * ‖deriv g 0‖ ≤ 32 * ‖critical j c‖^2 := by
    linarith only [m,t,u,mul_le_mul_of_nonneg_right h (norm_nonneg (deriv g 0)),
      dist_triangle (g 0) (g z) c,dist_comm (g z) (g 0)]
  have e := (a.toVisit.split_slope o d x₀).1
  rw [d] at e
  linarith only [e,mul_le_mul_of_nonneg_right b (norm_nonneg (dyn c (n+1)))]

end Controlled

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
