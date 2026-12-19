module

public import MandelbrotArea.RimReturnPlaneBranchWeight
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
import Mathlib.Analysis.Meromorphic.Order

/-!
# The cubic derivative quotient across ramified values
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
private lemma vanishing_order (a : AnalyticAt ℂ f x) (u : f x = 0) :
    0 < meromorphicOrderAt f x := by
  rw [← tendsto_zero_iff_meromorphicOrderAt_pos a.meromorphicAt,← u]
  exact a.continuousAt.continuousWithinAt

private lemma cubic (a : AnalyticAt ℂ f x) (u : f x = 0) (d : deriv f x = 0) :
    AnalyticAt ℂ (fun z ↦ (deriv f z)^3 / f z) x := by
  apply AnalyticAt.of_meromorphicOrderAt_pos _ (by simp [u])
  have q := vanishing_order a u
  by_cases i : meromorphicOrderAt f x = ⊤
  · have h : meromorphicOrderAt (fun z ↦ (deriv f z)^3 / f z) x = ⊤ := by
      rw [meromorphicOrderAt_eq_top_iff]
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp i] with z k
      simp [k]
    rw [h]; exact WithTop.coe_lt_top (0:ℤ)
  have v := vanishing_order a.deriv d
  have A := a.deriv.meromorphicAt
  have t : (fun z ↦ (deriv f z)^3 / f z) = deriv f * deriv f * logDeriv f := by
    funext z
    simp only [Pi.mul_apply,logDeriv,Pi.div_apply,← mul_div_assoc]
    ring
  rw [t,meromorphicOrderAt_mul (A.mul A) (show MeromorphicAt (logDeriv f) x from A.div a.meromorphicAt),
    meromorphicOrderAt_mul A A,meromorphicOrderAt_logDeriv_eq_neg_one a.meromorphicAt q.ne' i]
  by_cases w : meromorphicOrderAt (deriv f) x = ⊤
  · simp [w]
  lift meromorphicOrderAt (deriv f) x to ℤ using w with m h
  norm_cast at v
  have D : (0:ℤ) < m+m+(-1) := by omega
  have E := (WithTop.coe_lt_coe (α:=ℤ)).mpr D
  simpa only [WithTop.coe_zero,WithTop.coe_add,show ((↑(-1:ℤ)):WithTop ℤ) = -1 by rfl] using E

@[expose] public def product (y : Fin 6 → ℂ) (b : ℂ) := ∏ i, (b-y i)

@[expose] public def quotient (y : Fin 6 → ℂ) (g : ℂ → ℂ) (z : ℂ) :=
  deriv g z ^ 3 / product y (g z)

@[expose] public def RamifiedAt (y : Fin 6 → ℂ) (g : ℂ → ℂ) (z : ℂ) :=
  ∀ i, g z = y i → deriv g z = 0

private lemma analytic_prod (a : AnalyticAt ℂ g x) (s : Finset (Fin 6)) :
    AnalyticAt ℂ (fun z ↦ ∏ i ∈ s, (g z-y₁ i)) x := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact analyticAt_const
  | @insert i s b h =>
    simp only [Finset.prod_insert b]
    exact (a.sub analyticAt_const).mul h

public lemma analytic_quotient (l : Injective y₁) (a : AnalyticAt ℂ g x)
    (u : RamifiedAt y₁ g x) : AnalyticAt ℂ (quotient y₁ g) x := by
  by_cases t : ∃ i, g x = y₁ i
  · obtain ⟨i,q⟩ := t
    have E : quotient y₁ g = fun z ↦
        (deriv (fun w ↦ g w-y₁ i) z ^ 3 / (g z-y₁ i)) /
        ∏ j ∈ Finset.univ.erase i, (g z-y₁ j) := by
      funext z
      rw [quotient,product,deriv_sub_const,div_div,Finset.mul_prod_erase
        _ (fun j ↦ g z-y₁ j) (Finset.mem_univ i)]
    rw [E]
    exact (cubic (f:=fun z ↦ g z-y₁ i) (a.sub analyticAt_const) (sub_eq_zero.mpr q)
      (by rw [deriv_sub_const]; exact u i q)).div (analytic_prod a _)
      (Finset.prod_ne_zero_iff.mpr fun j d ↦ sub_ne_zero.mpr fun e ↦
        (Finset.mem_erase.mp d).1 (l (e.symm.trans q)))
  push Not at t
  exact (a.deriv.pow 3).div (analytic_prod a _)
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (t j))

end Branch

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
