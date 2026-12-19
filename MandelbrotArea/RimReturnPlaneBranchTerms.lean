module

public import MandelbrotArea.RimReturnPlaneBranchOrder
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
# A sum of seven absolute values detecting the derivative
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
@[expose] public def factor (y : Fin 6 → ℂ) (b : ℂ) :=
  1 + ∑ i, ‖b-y i‖

@[expose] public def mass (y : Fin 6 → ℂ) (g : ℂ → ℂ) (z : ℂ) :=
  ‖quotient y g z‖ * factor y (g z)

@[expose] public def terms (y : Fin 6 → ℂ) (g : ℂ → ℂ) :
    Option (Fin 6) → ℂ → ℂ
  | none => quotient y g
  | some i => fun z ↦ quotient y g z*(g z-y i)

public lemma factor_one (y : Fin 6 → ℂ) (b : ℂ) : 1 ≤ factor y b :=
  le_add_of_nonneg_right (by positivity)

public lemma mass_sum (y : Fin 6 → ℂ) (g : ℂ → ℂ) (z : ℂ) :
    (∑ i, ‖terms y g i z‖) = mass y g z := by
  rw [Fintype.sum_option]
  simp only [terms,norm_mul,mass,factor,mul_add,mul_one,Finset.mul_sum]

public lemma mass_continuous (l : Injective y₁) (a : AnalyticAt ℂ g x)
    (u : RamifiedAt y₁ g x) : ContinuousAt (mass y₁ g) x := by
  have t := (analytic_quotient l a u).continuousAt
  have h := a.continuousAt
  unfold mass factor
  fun_prop

public lemma terms_analytic (l : Injective y₁) (a : AnalyticAt ℂ g x)
    (u : RamifiedAt y₁ g x) (i : Option (Fin 6)) : AnalyticAt ℂ (terms y₁ g i) x := by
  have D := analytic_quotient l a u
  cases i with
  | none => exact D
  | some i => exact D.mul (a.sub analyticAt_const)

public lemma regular (w : 0 < mass y₁ g x) :
    quotient y₁ g x ≠ 0 ∧ ∀ i, g x ≠ y₁ i := by
  have h : quotient y₁ g x ≠ 0 := fun d ↦ by simp [mass,d] at w
  refine ⟨h,fun i e ↦ h ?_⟩
  rw [quotient,product,Finset.prod_eq_zero (Finset.mem_univ i)
    (show g x-y₁ i = 0 from sub_eq_zero.mpr e),div_zero]

public lemma terms_ne (w : 0 < mass y₁ g x)
    (i : Option (Fin 6)) : terms y₁ g i x ≠ 0 := by
  obtain ⟨q,d⟩ := regular w
  cases i with
  | none => exact q
  | some i => exact mul_ne_zero q (sub_ne_zero.mpr (d i))

private lemma norm_sq_bound (x y : ℂ) : ‖x‖^2 ≤ 2*(‖y+x‖^2+‖y‖^2) := by
  have h : ‖x‖ ≤ ‖y+x‖ + ‖y‖ := by simpa using norm_sub_le (y+x) y
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖y+x‖-‖y‖)]

/-- At a positive maximum this bound holds for each of the six distances. -/
public theorem maximum (l : Injective y₁) (a : AnalyticAt ℂ g x)
    (u : RamifiedAt y₁ g x) (p : 0 < gap r c x) (w : 0 < mass y₁ g x)
    (h : ∀ᶠ z in 𝓝 x, gap r c z^3 * mass y₁ g z ≤ gap r c x^3 * mass y₁ g x)
    (i : Fin 6) :
    gap r c x^2*‖deriv g x‖^2 ≤ 112*r^2*factor y₁ (g x)*(‖g x-y₁ i‖+‖g x-y₁ i‖^2) := by
  let Q := quotient y₁ g
  let F := fun z ↦ weight r c x z * Q z
  have J : F x = Q x := by simp [F,at_centre p]
  have D : DifferentiableAt ℂ F x :=
    ((analytic_weight _ _ _ _).mul (analytic_quotient l a u)).differentiableAt
  have V := weighted_deriv p (terms_analytic l a u) (terms_ne w)
    (by simpa only [mass_sum] using h)
  have N := V none
  have I := V (some i)
  rw [mass_sum] at N I
  have e : (fun z ↦ weight r c x z * terms y₁ g (some i) z) =
      (fun z ↦ F z * (g z-y₁ i)) := by
    funext z
    rw [terms,← mul_assoc]
  have K : deriv (fun z ↦ F z*(g z-y₁ i)) x =
      deriv F x*(g x-y₁ i)+Q x*deriv g x := by
    rw [deriv_fun_mul D (a.differentiableAt.sub_const _),deriv_sub_const,J]
  rw [e,K,terms,norm_mul] at I
  change gap r c x^2*‖deriv F x‖^2 ≤ 56*r^2*mass y₁ g x*‖Q x‖ at N
  have R := norm_sq_bound (Q x*deriv g x) (deriv F x*(g x-y₁ i))
  rw [norm_mul,norm_mul,mul_pow,mul_pow] at R
  apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr (regular w).1) 2)
  unfold Q at R N
  unfold mass at I N
  linarith only [I,mul_le_mul_of_nonneg_right N (sq_nonneg ‖g x-y₁ i‖),
    mul_le_mul_of_nonneg_left R (sq_nonneg (gap r c x))]

end Branch

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
