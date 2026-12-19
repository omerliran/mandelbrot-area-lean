module

public import MandelbrotArea.QuadFlightSample
public import MandelbrotArea.DiskPropagation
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
# Approximating the regular term on the whole test disk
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
@[expose] public def poly (b : Fin (N+1) → ℂ) (z : ℂ) := ∑ i, b i*z^(i:ℕ)

public lemma center (b : Fin (N+1) → ℂ) : poly b 0 = b 0 := by
  rw [poly,Fin.sum_univ_succ]
  simp

@[expose] public def Fits (H : ℂ → ℂ) (N : ℕ) (R ε : ℝ) : Prop :=
  ∃ b : Fin (N+1) → ℂ, ∀ z ∈ ball (0:ℂ) R, ‖H z-poly b z‖ ≤ ε*‖z‖^(N+1)

public lemma build (q : 0 < R) (h : AnalyticOnNhd ℂ H (ball 0 R))
    (a : ∀ z ∈ ball (0:ℂ) R, ‖H z‖ ≤ A) (N : ℕ) :
    Fits H N R (A*(2/R)^(N+1)) := by
  induction N generalizing H A with
  | zero =>
    refine ⟨fun _ ↦ H 0,?_⟩
    intro z m
    have e := sub_smul_dslope H 0 z
    rw [sub_zero,smul_eq_mul] at e
    simp [poly,← e]
    apply (mul_le_mul_of_nonneg_left (CenterCount.slope_bound h q a m) (norm_nonneg z)).trans
    exact le_of_eq (by ring)
  | succ N ih =>
    obtain ⟨b,t⟩ := ih (H:=dslope H 0) (fun x m ↦ (h x m).dslope)
      (fun _ m ↦ CenterCount.slope_bound h q a m)
    let d : Fin (N+2) → ℂ := Fin.cons (α:=fun _ ↦ ℂ) (H 0) b
    refine ⟨d,?_⟩
    intro z m
    have e : H z - poly d z = z*(dslope H 0 z - poly b z) := by
      have l := sub_smul_dslope H 0 z
      rw [sub_zero,smul_eq_mul] at l
      rw [poly,Fin.sum_univ_succ,poly,mul_sub,l,Finset.mul_sum]
      simp only [d,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
      rw [← sub_sub]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [e,norm_mul]
    apply (mul_le_mul_of_nonneg_left (t z m) (norm_nonneg z)).trans
    exact le_of_eq (by ring)

end Jet

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
