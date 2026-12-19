module

public import MandelbrotArea.QuadTaylorTraces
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
# Normalization preserves the transfer budget and the polynomial error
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
namespace Jet
variable {b₁ b₂ : Fin (N+1) → ℂ} {q₁ q₂ : ℝ} {α β : ℂ}
public lemma multiply (p : Budget c 0 F X) (x : ℂ) :
    Budget c 0 (fun z ↦ x*F z) (‖x‖*X) := by
  obtain ⟨G,t,g,v⟩ := p.transfer
  refine ⟨p.integrable.const_mul _,fun z ↦ x*G z,t.const_mul _,?_,?_⟩
  · simp only [zero_mul,sub_zero] at g ⊢
    filter_upwards [g] with z h
    linear_combination x*h
  simp only [norm_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left v (norm_nonneg _)

public lemma normalize (p : View u 0 F H a v R) (x : ℂ) (w : ‖x‖ ≤ B)
    (d : ∀ z ∈ ball (0:ℂ) R, ‖H z-poly b₁ z‖ ≤ 1/R*‖z‖^(N+1)) (r : 0 < R)
    (j : z ∈ zone 1 R) :
    ‖u^2*(x*F (u*z)) - series (x*a) (x*v) (x • b₁) z‖ ≤ B/R*‖z‖^(N+1) := by
  have e := p.formula _ j
  rw [mul_zero,sub_zero] at e
  have m : poly (x • b₁) z = x*poly b₁ z := by
    simp only [poly,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  rw [mul_left_comm,e,series,m,show x*(2*a/z^2+v/z+H z) -
    (2*(x*a)/z^2+x*v/z+x*poly b₁ z) = x*(H z-poly b₁ z) by ring,norm_mul]
  apply (mul_le_mul w (d z (mem_ball_zero_iff.mpr j.2)) (norm_nonneg _)
    ((norm_nonneg _).trans w)).trans
  exact le_of_eq (by field_simp)

end Jet

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
