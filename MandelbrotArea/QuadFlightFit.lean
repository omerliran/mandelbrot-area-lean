module

public import MandelbrotArea.QuadFlightLanding
public import MandelbrotArea.QuadProbeComparison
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
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Test disks in units of the final critical value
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
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
namespace Flight
open Punctures
variable {d₀ : ℝ} {p : ℕ} {ϕ ψ : ℂ → ℝ}
open Rescaling.Span
variable {L : ℝ}

public lemma room (s : Scale c n ‖critical n c‖ K) (j : 0 < n) (u : ‖c‖ ≤ 2)
    (v : 1 ≤ T) (d : Contacts.Deep c n (1000*T)) (l : K*L^2 < T)
    (e : 3*(K*L^2) ≤ ε*T) :
    ∃ R : ℝ, DeepLanding c n R (T*‖critical n c‖) ∧ T*‖critical n c‖ ≤ 1 ∧
      (‖critical n c‖*L)^2 < R ∧ 3*(‖critical n c‖*L)^2 ≤ ε*R := by
  obtain ⟨R,h⟩ := Powers.chart s.nz v d
  have a := h.radius
  have i := norm_pos_iff.mpr s.nz
  have o : 0 < ‖dyn c n‖ := pos_of_mul_pos_right (h.width.trans_eq h.size.symm) a.le
  have y : ‖dyn c n‖*‖critical n c‖ ≤ K := s.dyn.trans_le s.upper
  have k := mul_le_mul_of_nonneg_right y (sq_nonneg L)
  refine ⟨R,h,?_,?_,?_⟩
  · have b := d 0 j
    rw [show critical 0 c = c by rfl] at b
    linarith only [b,u]
  · apply lt_of_mul_lt_mul_right _ o.le
    rw [h.size]
    linarith only [mul_lt_mul_of_pos_right (k.trans_lt l) i]
  apply le_of_mul_le_mul_right _ o
  rw [mul_assoc ε,h.size]
  linarith only [mul_le_mul_of_nonneg_right e i.le,mul_le_mul_of_nonneg_right k i.le]

public lemma fit (h : DeepLanding c n R B) (u : ‖c‖ ≤ 2) (t : B ≤ 1)
    (d : (‖critical n c‖*(‖x‖+r))^2 < R) (v : r ≤ ‖x‖) :
    Tower c (n+1) (ball (critical n c*x) (‖critical n c‖*r)) := by
  refine tower u h t (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left v (norm_nonneg _)) ?_
  intro y m
  rw [mem_closedBall,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
  apply le_trans _ d.le
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [mem_ball,dist_eq_norm] at m
  have e := norm_sub_norm_le y (critical n c*x)
  rw [norm_mul] at e
  linarith only [m,e]

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
