module

public import MandelbrotArea.RimReturnPlaneBranchTransport
public import MandelbrotArea.SurgeryFlightPressureCofinal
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
# Unboundedly many candidate values from small shielded times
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
/-- Each scale supplies a marked value strictly beyond every previously
selected value. The threshold and the norm bound are uniform in the family. -/
public theorem values (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (N : ℕ) :
    ∃ r K : ℝ, 0 < r ∧ 1 ≤ K ∧ ∀ {κ₀ Z₀ H O U},
    (∀ i, ‖critical (κ₀ i) c‖ < r) → Tested c κ₀ (L:Filter ι) Z₀ B →
    IsOpen O → (Oᶜ).Countable → AnalyticOnNhd ℂ H O → ¬ EqOn H 0 O →
    IsOpen U → Dense U → (∀ x ∈ U, Regular (L:Filter ι) (forms c κ₀ Z₀) H x) →
    ∃ I : Finset ℂ, I.card = N ∧ ∀ y ∈ I, y ∈ criticalValues H O ∧ ‖y‖ ≤ K := by
  induction N with
  | zero =>
    refine ⟨1,1,one_pos,le_rfl,?_⟩
    intro κ₀ Z₀ H O U _ _ _ _ _ _ _ _ _
    exact ⟨∅,rfl,by simp⟩
  | succ N ih =>
    obtain ⟨r,M,p,m,V⟩ := ih
    obtain ⟨K,t,k,q,D⟩ := FlightPressure.cofinal s h b
      (show 1 ≤ M+1 by linarith only [m])
    refine ⟨min r t,max M K,lt_min p q,m.trans (le_max_left _ _),?_⟩
    intro κ₀ Z₀ H O U w T o e a z u d R
    obtain ⟨I,j,Y⟩ := V (fun i ↦ (w i).trans_le (min_le_left _ _)) T o e a z u d R
    choose n G P W A J using fun i ↦ D ((w i).trans_le (min_le_right _ _)) (T.shield i)
    obtain ⟨E,x,v,Q⟩ := passage L A
    have W₁ := dense_value s b k T Q o e a z u d R
    have Z : Tendsto (fun i ↦ ‖W i*P i‖) (L:Filter ι) (𝓝 ‖v*x‖) :=
      (Q.factor.mul Q.base).norm
    have t₀ : M+1 ≤ ‖v*x‖ := by
      apply ge_of_tendsto Z
      refine Eventually.of_forall fun i ↦ ?_
      have F : (M+1)*‖critical (κ₀ i) c‖ < ‖critical (n i) c‖ :=
        lt_of_not_ge (fun g ↦ (lt_irrefl _) (J i _ g))
      rw [(A i).final,mul_assoc,norm_mul,mul_comm (M+1)] at F
      exact (lt_of_mul_lt_mul_left F (norm_nonneg _)).le
    have T₁ : ‖v*x‖ ≤ K := by
      apply le_of_tendsto Z
      exact Eventually.of_forall (fun i ↦ by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (A i).inside.le).trans (A i).size)
    have w₀ : v*x ∉ I := fun r ↦ (show M < ‖v*x‖ by linarith only [t₀]).not_ge (Y _ r).2
    refine ⟨insert (v*x) I,by rw [Finset.card_insert_of_notMem w₀,j],?_⟩
    intro y t
    rcases Finset.mem_insert.mp t with rfl|r
    · exact ⟨W₁,T₁.trans (le_max_right _ _)⟩
    exact ⟨(Y y r).1,(Y y r).2.trans (le_max_left _ _)⟩

end Branch

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
