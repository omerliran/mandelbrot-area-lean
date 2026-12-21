module

public import MandelbrotArea.RimReturnPlaneIntervalsBlock
public import MandelbrotArea.RimReturnPlaneIntervalsCriterion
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
/-!
# Extract simultaneous intervals with small endpoint weights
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

/-- A disjoint family with a large sum after endpoint deductions
has a subfamily of individually significant intervals, still paying
the endpoint deductions. -/
public theorem extract (c : ℂ) (e : 0 < ε)
    (h : 2*ε*weights c n < variation (gain c M) (n+1)) :
    ∃ I, Separate (n+1) I ∧
      (∀ t ∈ I, ε*mass c t + M*ends c t < signed c t) ∧
      ε*weights c n + M*(∑ t ∈ I, ends c t) < ∑ t ∈ I, signed c t := by
  obtain ⟨S,A,Y⟩ := attained (gain c M) (n+1)
  let D := fun t ↦ ε*mass c t < gain c M t
  let I := S.filter D
  let J := S.filter (fun t ↦ ¬ D t)
  have sub (U : Finset (ℕ × ℕ)) (s : U ⊆ S) : Separate (n+1) U :=
    ⟨fun t y ↦ A.bounds t (s y),fun t y z u ↦ A.apart t (s y) z (s u)⟩
  refine ⟨I,sub I (Finset.filter_subset ..),?_,?_⟩
  · intro t y
    rw [← lt_sub_iff_add_lt,← gain_eq]
    exact (Finset.mem_filter.mp y).2
  have U : ∑ t ∈ J, gain c M t ≤ ε*weights c n := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mass_bound c (sub J (Finset.filter_subset ..))) e.le)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t y ↦ le_of_not_gt (Finset.mem_filter.mp y).2
  have W : (∑ t ∈ I, gain c M t)+(∑ t ∈ J, gain c M t) =
      variation (gain c M) (n+1) :=
    (Finset.sum_filter_add_sum_filter_not S D _).trans Y
  have G : (∑ t ∈ I, gain c M t) =
      (∑ t ∈ I, signed c t)-M*(∑ t ∈ I, ends c t) := by
    simp only [gain_eq,Finset.sum_sub_distrib,Finset.mul_sum]
  linarith only [h,U,W,G]

/-- A nearby parameter center forces these strongly biased intervals
for every fixed deduction coefficient, once r is small enough. -/
public theorem center_intervals (s : InfiniteReturns c) (b : 1 ≤ B) (u : 1 ≤ L) :
    ∃ ε > (0:ℝ), ∀ M : ℝ, 1 ≤ M → ∃ d > (0:ℝ),
      ∀ {k n : ℕ}, Shielded c k B → ‖critical k c‖ < d → n ≤ k →
      weights c n*proximity c n ≤ L*‖critical k c‖^2 →
      ∃ I, Separate (n+1) I ∧
        (∀ t ∈ I, ε*mass c t + M*ends c t < signed c t) ∧
        ε*weights c n + M*(∑ t ∈ I, ends c t) < ∑ t ∈ I, signed c t := by
  obtain ⟨η,p,H⟩ := Response.obstruction s b u
  refine ⟨η/4,by positivity,?_⟩
  intro M m
  obtain ⟨d,q,F⟩ := H (2*M) (by linarith only [m])
  obtain ⟨Y,P,Q⟩ := sufficient s (zero_le_one.trans m)
  refine ⟨d,q,?_⟩
  intro k n U D I A
  apply extract c (by positivity)
  linarith only [F U D I A Y (fun i _ ↦ P i),Q n]
end Intervals
end Response
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
