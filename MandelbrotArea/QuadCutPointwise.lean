module

public import MandelbrotArea.QuadCutMass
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
# Uniform majorants at the two endpoints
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

/-- Bounds for the rescaled critical value. -/
public structure Scale (c : ℂ) (n : ℕ) (r K : ℝ) : Prop where
  one : 1 ≤ K
  radius : ‖critical n c‖ = r
  upper : ‖model n c‖ ≤ K
  lower : 1 ≤ K*‖model n c‖

namespace Scale
variable (s : Scale c n r K)
include s

public lemma pos : 0 < K := one_pos.trans_le s.one

public lemma dyn : ‖MandelbrotArea.Periods.dyn c n‖ * r = ‖model n c‖ := by
  rw [model,norm_mul,s.radius]

public lemma nz : critical n c ≠ 0 := by
  intro e
  have p := s.lower
  rw [model,e,mul_zero,norm_zero,mul_zero] at p
  exact (by norm_num : ¬(1:ℝ) ≤ 0) p

end Scale

namespace Tube
variable (h : Tube c n r R B) (s : Scale c n r K)
include h s

public lemma terminal_bound (z : ℂ) :
    ‖1/(z-critical n c)^2 - principal c n n r z‖ ≤ 16*K^2/r^2 := by
  have p := h.pos
  have v := s.pos
  rw [terminal]
  by_cases m : z ∈ patch c n r
  · rw [indicator_of_mem m,sub_self,norm_zero]
    positivity
  rw [indicator_of_notMem m,sub_zero,norm_div,norm_one,norm_pow]
  have e : r^2 * ‖dyn c n‖ / 4 ≤ ‖z-critical n c‖ :=
    le_of_not_gt (fun b ↦ m (h.inner le_rfl (mem_ball.mpr (by rwa [dist_eq_norm]))))
  have l : r ≤ 4*K*‖z-critical n c‖ := by
    have x := s.lower
    rw [← s.dyn] at x
    linarith only [mul_le_mul_of_nonneg_right x p.le,mul_le_mul_of_nonneg_left e v.le]
  have t : 0 < ‖z-critical n c‖ := pos_of_mul_pos_right (p.trans_le l) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ p.le l 2]

public lemma near (v : z ≠ 0) (m : z ≠ critical n c) :
    ‖residual c n r z‖ ≤
    (24+16*K^2)/r^2 + r⁻¹ * ‖z⁻¹-(z-critical n c)⁻¹‖ := by
  have w : residual c n r z =
      ((2/z^2 - start c n r z) - (1/(z-critical n c)^2 - principal c n n r z)) +
      (critical n c)⁻¹ * (z⁻¹-(z-critical n c)⁻¹) := by
    rw [residual,← localized s.nz v m,pole]
    ring
  rw [w]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_inv,s.radius,add_div]
  exact add_le_add ((norm_sub_le _ _).trans
    (add_le_add (h.initial_bound z) (h.terminal_bound s z))) le_rfl

public lemma far (m : 4*K*r ≤ ‖z‖) :
    ‖residual c n r z‖ ≤ 16*r*(‖z‖^3)⁻¹ := by
  have p := h.pos
  have l := mul_le_mul_of_nonneg_right s.one p.le
  have a : 2*r ≤ ‖z‖ := by linarith only [p,l,m]
  have d : quad c z ∉ patch c 0 r := by
    rw [initial,mem_closedBall,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
    exact not_le.mpr (pow_lt_pow_left₀ (by linarith only [p,a]) p.le (by decide))
  have e : z ∉ patch c n r := by
    intro g
    have t := mem_closedBall.mp (h.outer le_rfl g)
    rw [dist_eq_norm,show 2*r^2*‖dyn c n‖ = 2*(‖dyn c n‖*r)*r by ring,
      s.dyn] at t
    have j := norm_sub_norm_le z (critical n c)
    rw [s.radius] at j
    linarith only [m,t,j,mul_le_mul_of_nonneg_right s.upper p.le,l,p]
  rw [residual,start,absent d,mul_zero,sub_zero,absent e,add_zero,← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (by linarith only [a,p]) _)]
  rw [← s.radius] at a ⊢
  exact defect_bound a

end Tube

end Cutoff

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
