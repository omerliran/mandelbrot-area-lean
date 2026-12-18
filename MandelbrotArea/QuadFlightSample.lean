module

public import MandelbrotArea.QuadFlightFit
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
# One small-loss sample for the quadratic rescaling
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
public theorem sample (b : Budget c 0 F X) (s : Scale c n ‖critical n c‖ K)
    (j : 0 < n) (u : ‖c‖ ≤ 2) (v : 1 ≤ T) (d : Contacts.Deep c n (1000*T))
    (l : K*(‖x‖+r)^2 < T) (e : 3*(K*(‖x‖+r)^2) ≤ ε*T)
    (r₀ : 0 < r) (xr : r ≤ ‖x‖) (a₀ : 4*X < r^2*π*δ) :
    ∃ z ∈ ball x r, ∃ y w : ℂ,
      ‖y - (1 + model n c*z^2)‖ ≤ ε*‖model n c‖*‖z‖^2 ∧
      ‖w - 2*(model n c*z)‖ ≤ 2*ε*‖model n c*z‖ ∧
      deficit (critical n c^2*F (critical n c*z))
        (w^2*(critical n c^2*F (critical n c*y))) < δ := by
  obtain ⟨R,h,t,p,q⟩ := room s j u v d l e
  obtain ⟨z,m,k⟩ := witness b u r₀ s.nz a₀ (fit h u t p xr)
  have o := norm_pos_iff.mpr s.nz
  have g : dist (quad c (critical n c*z)) c ≤ (‖critical n c‖*(‖x‖+r))^2 := by
    rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow,norm_mul]
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_left _ o.le
    rw [mem_ball,dist_eq_norm] at m
    linarith only [m,norm_sub_norm_le z x]
  obtain ⟨a,f⟩ := Shape.square h (g.trans_lt p) ((mul_le_mul_of_nonneg_left g
    (by norm_num : (0:ℝ) ≤ 3)).trans q)
  let y := (quad c)^[n+1] (critical n c*z)/critical n c
  have i : critical n c*y = (quad c)^[n+1] (critical n c*z) := mul_div_cancel₀ _ s.nz
  rw [← i,← mul_assoc,← mul_assoc,← model] at a
  rw [← mul_assoc (dyn c n),← model] at f
  refine ⟨z,m,y,mulAt c (critical n c*z) (n+1),?_,f,?_⟩
  · have r : 0 < ‖model n c‖ :=
      pos_of_mul_pos_right (one_pos.trans_le s.lower) (one_pos.trans_le s.one).le
    rw [show model n c*y-(model n c*z)^2-model n c =
      model n c*(y-(1+model n c*z^2)) by ring,norm_mul,norm_mul] at a
    apply le_of_mul_le_mul_left _ r
    linarith only [a]
  rw [i,mul_left_comm]
  exact k

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
