module

public import MandelbrotArea.RimReturnPlaneBranchTerms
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
# Comparison with the nearest of six distinct values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
namespace Branch
open scoped ComplexConjugate
variable {σ₀ : Type} [Fintype σ₀] {D₁ : σ₀ → ℂ → ℂ} {y₁ : Fin 6 → ℂ}
/-- Constants depending only on the positions of the values. -/
public theorem separation (l : Injective y₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, ∃ i : Fin 6,
    factor y₁ z ≤ C*(1+‖z-y₁ i‖) ∧
    ‖z-y₁ i‖*(1+‖z-y₁ i‖)^5 ≤ C^5*‖product y₁ z‖ := by
  obtain ⟨U,h⟩ := Finite.bddAbove_range (fun p : Fin 6 × Fin 6 ↦ ‖y₁ p.1-y₁ p.2‖)
  obtain ⟨B,q⟩ := Finite.bddAbove_range (fun p : Fin 6 × Fin 6 ↦ 1+2/‖y₁ p.1-y₁ p.2‖)
  let C := max (7+6*U) B
  have W (i j : Fin 6) : ‖y₁ i-y₁ j‖ ≤ U := h ⟨(i,j),rfl⟩
  have a := (norm_nonneg _).trans (W 0 0)
  have J : 7+6*U ≤ C := le_max_left _ _
  have c : 1 ≤ C := by linarith
  refine ⟨C,c,fun z ↦ ?_⟩
  obtain ⟨i,o,L⟩ := Finset.exists_min_image Finset.univ (fun i ↦ ‖z-y₁ i‖) Finset.univ_nonempty
  refine ⟨i,?_,?_⟩
  · have V (j : Fin 6) (_ : j ∈ Finset.univ) : ‖z-y₁ j‖ ≤ ‖z-y₁ i‖+U :=
      (norm_sub_le_norm_sub_add_norm_sub z (y₁ i) (y₁ j)).trans
        (add_le_add le_rfl (W i j))
    have P := Finset.sum_le_card_nsmul _ _ _ V
    simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at P
    unfold factor
    nlinarith only [J,P,mul_nonneg (show 0 ≤ C-6 by linarith) (norm_nonneg (z-y₁ i))]
  have T (j : Fin 6) (m : j ∈ Finset.univ.erase i) :
      1+‖z-y₁ i‖ ≤ C*‖z-y₁ j‖ := by
    have p := norm_pos_iff.mpr (sub_ne_zero.mpr (l.ne (Finset.mem_erase.mp m).1.symm))
    have g : 1+2/‖y₁ i-y₁ j‖ ≤ C := (q ⟨(i,j),rfl⟩).trans (le_max_right _ _)
    have t := norm_sub_le_norm_sub_add_norm_sub (y₁ i) z (y₁ j)
    rw [norm_sub_rev (y₁ i) z] at t
    have a₀ := L j (Finset.mem_univ _)
    have f : ‖y₁ i-y₁ j‖ ≤ 2*‖z-y₁ j‖ := by linarith only [a₀,t]
    have b := (le_div_iff₀ p).mpr (show 1*‖y₁ i-y₁ j‖ ≤ 2*‖z-y₁ j‖ by simpa)
    rw [mul_div_right_comm] at b
    linarith only [a₀,b,mul_le_mul_of_nonneg_right g (norm_nonneg (z-y₁ j))]
  have R := Finset.prod_le_prod₀ (f:=fun _ ↦ 1+‖z-y₁ i‖)
    (g:=fun j ↦ C*‖z-y₁ j‖) (fun _ _ ↦ by positivity) T
  rw [Finset.prod_const,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_erase_of_mem o,Finset.card_univ,Fintype.card_fin] at R
  rw [product,norm_prod,← Finset.mul_prod_erase _ _ o]
  rw [mul_left_comm (C^5)]
  exact mul_le_mul_of_nonneg_left R (norm_nonneg (z-y₁ i))

public theorem product_bound (y : Fin 6 → ℂ) (T : ℝ) :
    ∃ U : ℝ, 0 < U ∧ ∀ z : ℂ, ‖z‖ ≤ T → ‖product y z‖ ≤ U := by
  obtain ⟨A,h⟩ := Finite.bddAbove_range (fun j ↦ ‖y j‖)
  let V := max 1 (T+A)
  have p := zero_lt_one.trans_le (le_max_left (1:ℝ) (T+A))
  refine ⟨V^6,pow_pos p _,fun z d ↦ ?_⟩
  have k (j : Fin 6) (_ : j ∈ Finset.univ) : ‖z-y j‖ ≤ V :=
    (norm_sub_le _ _).trans ((add_le_add d (h ⟨j,rfl⟩)).trans (le_max_right _ _))
  rw [product,norm_prod]
  simpa using Finset.prod_le_prod₀ (f:=fun j ↦ ‖z-y j‖) (g:=fun _ ↦ V)
    (fun _ _ ↦ norm_nonneg _) k

end Branch

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
