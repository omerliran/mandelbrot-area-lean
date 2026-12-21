module

public import MandelbrotArea.RimReturnPlaneRootOccupy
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
# Area packing for central entries of all durations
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
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- Pack over any finite set of durations, allowing any number
of distinct preimages of a single target at each duration. -/
public theorem disks_sum {I : Finset ι} {Z : ι → ℂ} {N : ι → ℕ}
    (r : 0 < R) (A : ∀ i ∈ I, DeepHit c (Z i) (N i) t)
    (B : ∀ i ∈ I, dist (Z i) x + foot c (Z i) (N i) t ≤ R)
    (E : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → N i = N j →
      (quad c)^[N i] (Z i) = (quad c)^[N j] (Z j) ∧ Z i ≠ Z j) :
    (∑ i ∈ I, (‖mulAt c (Z i) (N i)‖⁻¹)^2) * (t/4)^2 ≤ R^2 := by
  let u i := foot c (Z i) (N i) t
  let F i := ball (Z i) (u i)
  have U : (⋃ i ∈ I, F i) ⊆ ball x R := by
    intro z a
    obtain ⟨i,w,e⟩ := mem_iUnion₂.mp a
    exact mem_ball.mpr ((dist_triangle z (Z i) x).trans_lt (by
      linarith only [B i w,show dist z (Z i) < foot c (Z i) (N i) t from mem_ball.mp e]))
  have D : (I : Set ι).PairwiseDisjoint F := by
    intro i a j b l
    apply Set.disjoint_left.mpr
    intro z s h
    obtain ⟨q,k⟩ := (A i a).overlap (A j b) s h
    obtain ⟨v,w⟩ := E i a j b l q
    exact w (k v)
  have M := measureReal_mono (μ:=volume) U measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset D (fun _ _ ↦ measurableSet_ball)
    (fun _ _ ↦ measure_ball_lt_top.ne),Univalent.Cut.ball_area _ (by positivity)] at M
  apply le_of_mul_le_mul_right _ Real.pi_pos
  rw [Finset.sum_mul,Finset.sum_mul]
  apply le_trans (le_of_eq _) M
  apply Finset.sum_congr rfl
  intro i w
  unfold F u
  rw [Univalent.Cut.ball_area _ (A i w).size.1.le,foot]
  ring

/-- A bound for a single disk or many disks centered within R of zero. -/
public theorem source_sum {I : Finset ι} {Z : ι → ℂ} {N : ι → ℕ}
    (r : 0 < R) (A : ∀ i ∈ I, DeepHit c (Z i) (N i) t)
    (B : ∀ i ∈ I, ‖Z i‖ ≤ R)
    (E : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → N i = N j →
      (quad c)^[N i] (Z i) = (quad c)^[N j] (Z j) ∧ Z i ≠ Z j) :
    (∑ i ∈ I, (‖mulAt c (Z i) (N i)‖⁻¹)^2) * (t/4)^2 ≤ (2*R)^2 := by
  apply disks_sum (x:=0) (by positivity) A _ E
  intro i w
  rw [dist_zero_right]
  linarith only [(A i w).size.2,B i w,r]
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
