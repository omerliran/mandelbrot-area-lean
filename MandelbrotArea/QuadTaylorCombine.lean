module

public import MandelbrotArea.QuadTaylorData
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
# Combining estimates on the analytic terms before and after pairing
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
namespace Fits

public lemma mono (h : Fits H N R ε) (s : r ≤ R) (d : ε ≤ δ) : Fits H N r δ := by
  obtain ⟨b,h⟩ := h
  exact ⟨b, fun z m ↦ (h z (ball_subset_ball s m)).trans
    (mul_le_mul_of_nonneg_right d (by positivity))⟩

public lemma pair (j : Fits H N R ε) (l : Fits G N R δ) (x : ℂ) :
    Fits (fun z ↦ H z - x*G z) N R (ε+‖x‖*δ) := by
  obtain ⟨b,j⟩ := j
  obtain ⟨d,l⟩ := l
  refine ⟨fun i ↦ b i-x*d i,?_⟩
  intro z m
  have i : poly (fun i ↦ b i-x*d i) z = poly b z - x*poly d z := by
    simp only [poly,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]
  rw [i,show H z - x*G z - (poly b z - x*poly d z) =
      (H z-poly b z)-x*(G z-poly d z) by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,add_mul,mul_assoc]
  exact add_le_add (j z m) (mul_le_mul_of_nonneg_left (l z m) (norm_nonneg _))

public theorem add {I : Finset ℕ} {H : ℕ → ℂ → ℂ} {D : ℕ → ℝ}
    (t : ∀ i ∈ I, Fits (H i) N R (D i)) :
    Fits (fun z ↦ ∑ i ∈ I, H i z) N R (∑ i ∈ I, D i) := by
  unfold Fits at t
  choose! a h using t
  refine ⟨fun j ↦ ∑ i ∈ I, a i j,?_⟩
  intro z m
  have e : poly (fun j ↦ ∑ i ∈ I, a i j) z = ∑ i ∈ I, poly (a i) z := by
    simp only [poly,Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [e,← Finset.sum_sub_distrib,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i l ↦ h i l z m)

public lemma norm_lower (p : 0 < R) (s : ∀ z ∈ ball (0:ℂ) R,
    ‖H z-poly b₁ z‖ ≤ ε*‖z‖^(N+1)) : ‖H 0‖ ≤ ‖b₁‖ := by
  have y := s _ (mem_ball_self p)
  rw [center,norm_zero,zero_pow (by omega),mul_zero] at y
  rw [sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm y (norm_nonneg _)))]
  exact norm_le_pi_norm _ _

end Fits

end Jet

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
