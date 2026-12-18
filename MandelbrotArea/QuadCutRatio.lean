module

public import MandelbrotArea.QuadCutSize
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Control of the pulled back double pole near the critical point
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
namespace Cutoff

public lemma quotient (p : 0 ≤ ε) (s : ε ≤ 1/2) (v : w ≠ 0)
    (h : ‖x-w‖ ≤ ε*‖w‖) (j : ‖y-w‖ ≤ ε*‖w‖) :
    ‖1 - (x/y)^2‖ ≤ 24*ε := by
  have a := norm_pos_iff.mpr v
  have b : ‖w‖ ≤ 2*‖y‖ := by
    have t := norm_sub_norm_le w y
    rw [norm_sub_rev] at t
    linarith only [t,j,mul_le_mul_of_nonneg_right s a.le]
  have c : 0 < ‖y‖ := by linarith
  have d := norm_pos_iff.mp c
  have k : ‖y-x‖ ≤ 2*ε*‖w‖ := by
    have t := norm_sub_le (y-w) (x-w)
    rw [sub_sub_sub_cancel_right] at t
    linarith only [h,j,t]
  have l : ‖y+x‖ ≤ 3*‖w‖ := by
    linarith only [norm_add_le y x,norm_sub_norm_le x w,norm_sub_norm_le y w,
      mul_le_mul_of_nonneg_right s a.le,h,j]
  rw [show 1 - (x/y)^2 = (y-x)*(y+x)/y^2 by field_simp; ring,
    norm_div,norm_mul,norm_pow,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2*ε*(2*‖y‖))*(3*(2*‖y‖)) := by
      apply mul_le_mul (k.trans (by gcongr)) (l.trans (by gcongr)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

namespace Tube
variable (h : Tube c n r R B)
include h

public lemma source_ratio (v : z ≠ 0) (q : ‖z‖ ≤ r) :
    ‖1 - (z^2*mulAt c (quad c z) n / ((quad c)^[n] (quad c z)-critical n c))^2‖ ≤
      24 * (‖z‖^2 / (2*r^2)) := by
  have p := h.pos
  have l := pow_le_pow_left₀ (norm_nonneg _) q 2
  have a : dist (quad c z) c = ‖z‖^2 := by
    rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
  have j : dist (quad c z) c < R := by linarith only [a,l,h.room,h.land.radius]
  have s : 3*dist (quad c z) c ≤ (‖z‖^2 / (2*r^2))*R := by
    rw [a,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h.room (sq_nonneg ‖z‖)]
  have y := Punctures.Shape.slow_image h.land j s
  rw [quad,add_sub_cancel_right,norm_pow] at y
  refine quotient (w:=dyn c n*z^2) (by positivity) ?_
    (mul_ne_zero (h.regular le_rfl) (pow_ne_zero _ v)) ?_ ?_
  · rw [div_le_iff₀ (by positivity)]
    linarith only [l]
  · rw [mul_comm (z^2),← sub_mul,norm_mul,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Punctures.Shape.slow_deriv h.land j s) (norm_nonneg _)
  · rw [norm_mul,norm_pow,← mul_assoc]
    exact y

public lemma initial_bound (z : ℂ) : ‖2/z^2 - start c n r z‖ ≤ 24/r^2 := by
  have p := h.pos
  by_cases v : z = 0
  · rw [v,start]
    simp
    positivity
  have x := norm_pos_iff.mpr v
  by_cases q : ‖z‖ ≤ r
  · have e : quad c z ∈ patch c 0 r := by
      rw [initial,mem_closedBall,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
      exact pow_le_pow_left₀ x.le q _
    rw [start,principal,indicator_of_mem e,Nat.sub_zero,(state _ _ _).2.deriv]
    change ‖2/z^2 - 2*z^2 * (mulAt c (quad c z) n / _)^2‖ ≤ _
    have m (y u : ℂ) : 2/z^2 - 2*z^2 * (y/u)^2 = 2/z^2 * (1-(z^2*y/u)^2) := by
      rw [mul_div_assoc,mul_pow]
      field_simp
    rw [m,norm_mul,norm_div,norm_pow,Complex.norm_two]
    apply (mul_le_mul_of_nonneg_left (h.source_ratio v q) (by positivity)).trans
    exact le_of_eq (by field_simp)
  · have e : quad c z ∉ patch c 0 r := by
      rw [initial,mem_closedBall,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
      exact not_le.mpr (pow_lt_pow_left₀ (lt_of_not_ge q) p.le (by decide))
    rw [start,principal,indicator_of_notMem e,mul_zero,sub_zero,
      norm_div,norm_pow,Complex.norm_two]
    have l := le_of_not_ge q
    gcongr
    norm_num

end Tube

end Cutoff

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
