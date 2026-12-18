module

public import MandelbrotArea.PassageVertical
public import MandelbrotArea.Subwindow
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The two rescalings

The phase scale is the derivative of the inverse branch, while
the parameter scale is its square divided by the transverse slope.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open NeutralCycle
variable {c p z v x w : ℂ} {q m i n : ℕ} {r d R k : ℝ}

variable {G H : ℂ × ℂ → ℂ} {b : ℂ → ℂ} {A : ℝ}
variable {D a ρ τ s u y : ℂ} {B : ℝ}
variable {W : Window}

public structure Prepared (W : Window) (c D : ℂ) (r d B : ℝ) (H : ℂ × ℂ → ℂ) (m : ℕ) :
    Prop extends Tube c D r d B H m where
  close : dist W.a c ≤ r
  diagonal : H (W.a,0) = W.a
  phase : deriv (fun z ↦ H (W.a,z)) 0 = W.r
  parameter : D * W.t = W.r^2
  period : W.q = m+1

public theorem Tube.prepare (h : Tube c D r d B H m) :
    ∃ W, Prepared W c D r d B H m := by
  obtain ⟨a,l,o⟩ := h.center
  let ρ := deriv (fun z ↦ H (a,z)) 0
  have v : ρ ≠ 0 := h.phase_slope l
  exact ⟨⟨a,ρ^2/D,ρ,m+1,div_ne_zero (pow_ne_zero _ v) h.cross,v,Nat.succ_pos _⟩,
    h,l,o,rfl,mul_div_cancel₀ _ h.cross,rfl⟩

namespace Prepared

variable (h : Prepared W c D r d B H m)
include h

public lemma rate : ‖W.r‖ * r ≤ B := by
  have y := h.speed h.close
  rw [h.phase] at y
  exact (le_div_iff₀ h.radius).mp y

public lemma gap_scale : 3 * ‖W.r‖ < d := by
  apply lt_of_mul_lt_mul_right _ h.radius.le
  linarith [h.rate,h.safe,mul_pos h.gap h.radius]

public lemma phase_scale : 21 * ‖W.r‖ < r := by
  apply lt_of_mul_lt_mul_right _ h.radius.le
  linarith [h.rate,h.small,sq_pos_of_pos h.radius]

public lemma shift : ‖D‖ * ‖W.t‖ = ‖W.r‖^2 := by
  rw [← norm_mul,h.parameter,norm_pow]

public lemma param_scale : 4 * ‖W.t‖ < r := by
  have t : ‖W.r‖ < ‖D‖ := by
    apply lt_of_mul_lt_mul_right _ h.radius.le
    linarith [h.rate,h.thin,mul_pos (norm_pos_iff.mpr h.cross) h.radius]
  apply lt_of_mul_lt_mul_left _ (norm_nonneg D)
  have a := mul_lt_mul_of_pos_right t W.pos_r
  have b := mul_lt_mul_of_pos_left h.phase_scale (norm_pos_iff.mpr h.cross)
  linarith [h.shift,sq_pos_of_pos W.pos_r]

omit h in
public lemma param_dist (W : Window) (k : ‖s‖ ≤ 4) : dist (W.param s) W.a ≤ 4*‖W.t‖ := by
  rw [dist_eq_norm,Window.param,add_sub_cancel_left,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right k (norm_nonneg _)

public lemma near (k : ‖s‖ ≤ 4) : dist (W.param s) W.a < r :=
  (param_dist W k).trans_lt h.param_scale

public lemma inside (k : ‖s‖ ≤ 4) : dist (W.param s) c ≤ 3*r :=
  (dist_triangle _ W.a _).trans (by linarith [h.close,h.near k,h.radius])

public lemma box : W.box ⊆ closedBall c (3*r) := by
  rintro _ ⟨s,l,rfl⟩
  exact h.inside ((mem_closedBall_zero_iff.mp l).trans (by norm_num))

public lemma target (o : ‖y‖ ≤ 21) : ‖W.r*y‖ < r := by
  rw [norm_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_right o W.pos_r.le).trans_lt h.phase_scale

end Prepared

end
end MandelbrotArea.Periods.Renorm.Landing
