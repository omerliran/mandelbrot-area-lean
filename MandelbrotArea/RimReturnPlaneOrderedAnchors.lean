module

public import MandelbrotArea.RimReturnPlaneOrderedLocalSeparate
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
# Countably many fixed points outside identity disks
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

open Continuation

/-- Fixed points of limiting return charts, leaving out open sets on
which some sequence already converges to the identity. -/
@[expose] public def anchors (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (d A : ℝ) :=
  {o : ℂ | o ∉ reversible l c κ₀ ∧ d ≤ ‖o‖ ∧
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in l, ∃ x y : ℂ, dist x o ≤ ρ ∧ dist y o ≤ ρ ∧
      landing c (critical (κ₀ i) c) d A x y}

public theorem anchors_countable (L : Ultrafilter ι) (s : InfiniteReturns c)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (p : 0 < d) (a : 0 < A) :
    (anchors (L:Filter ι) c κ₀ d A).Countable := by
  let X := anchors (L:Filter ι) c κ₀ d A
  have b : IsLindelof X := isLindelof_iff_lindelofSpace.mpr inferInstance
  apply b.countable_of_isDiscrete
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro o m
  let E := Target o d '' contacts (L:Filter ι) c κ₀ o d (A/2)
  have Y : E.Finite := (Continuation.finite
    (local_separate L s q m.1 p (half_pos a) (by unfold size;positivity)) p m.2.1).image _
  have N : 0 < d/128 := by positivity
  refine ⟨ball o (d/128) \ (E \ {o}),isOpen_ball.sdiff Y.sdiff.isClosed,?_⟩
  ext z
  constructor
  · rintro ⟨⟨g,h⟩,j⟩
    by_contra! f
    apply h
    exact ⟨⟨unit o d z,point_contact L s q p m.2.1 (mem_ball.mp g) j.2.2,target_unit _ _ p⟩,f⟩
  intro h
  obtain rfl := mem_singleton_iff.mp h
  exact ⟨⟨mem_ball_self N,fun t ↦ t.2 rfl⟩,m⟩

@[expose] public def exceptions (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) :=
  ⋃ n : ℕ, anchors l c κ₀ (resolution n) (resolution n)

public theorem exceptions_countable (L : Ultrafilter ι) (s : InfiniteReturns c)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0)) :
    (exceptions (L:Filter ι) c κ₀).Countable :=
  countable_iUnion (fun _ ↦ anchors_countable L s q (resolution_pos _) (resolution_pos _))

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
