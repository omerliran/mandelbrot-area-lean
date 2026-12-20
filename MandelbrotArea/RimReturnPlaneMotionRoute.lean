module

public import MandelbrotArea.RimReturnPlaneMotionMove
public import MandelbrotArea.RimReturnPlaneFlightPassage
public import MandelbrotArea.RimReturnPlaneFlightDetour
public import MandelbrotArea.RimReturnPlaneFlightScatter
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
# Uniform landing estimates are locally constant as a property of the target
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
/-- Uniform separation from the critical values for any fixed
number of additional blocks. The time threshold may depend on the
number of blocks, the size of the hole may not. -/
@[expose] public def openTargets (l : Filter ι) (c : ℂ) (κ τ : ι → ℕ) : Set ℂ :=
  {x | ∃ d : ℝ, 0 < d ∧ ∀ m : ℕ, ∀ᶠ v in l,
    ∀ i ≤ κ v + m*τ v, d ≤ dist (critical i c/critical (κ v) c) x}

@[expose] public def landable (l : Filter ι) (c : ℂ) (κ τ : ι → ℕ) (x : ℂ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, ∀ᶠ v in l,
    ∀ n : ℕ, 0 < n → n ≤ κ v + m*τ v → Landing c (critical (κ v) c) n x K

public lemma landable_zero : landable l c κ₀ ν₀ 0 :=
  ⟨1,one_pos,fun _ ↦ Eventually.of_forall fun _ _ _ _ ↦ landing_zero _ _ _⟩

public lemma target_neighborhood (s : InfiniteReturns c) (h : x ∈ openTargets l c κ₀ ν₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r, y ∈ openTargets l c κ₀ ν₀ ∧
      (landable l c κ₀ ν₀ x ↔ landable l c κ₀ ν₀ y) := by
  obtain ⟨d,p,H⟩ := h
  refine ⟨d/64,by positivity,?_⟩
  intro y m
  have q := mem_ball.mp m
  have Y : ∀ M : ℕ, ∀ᶠ v in l, ∀ i ≤ κ₀ v + M*ν₀ v,
      d/2 ≤ dist (critical i c/critical (κ₀ v) c) y := by
    intro M
    filter_upwards [H M] with v G i t
    linarith only [G i t,dist_triangle (critical i c/critical (κ₀ v) c) y x,q,p]
  refine ⟨⟨d/2,half_pos p,Y⟩,?_,?_⟩
  · rintro ⟨K,b₀,F⟩
    refine ⟨2*(K+d/2),by positivity,?_⟩
    intro M
    filter_upwards [F M,Y M] with v A B n a e
    exact (A n a e).move (half_pos p) b₀ (s.no_center _) a
      (by rw [dist_comm]; linarith only [p,q]) (fun i z ↦ B i (z.le.trans e))
  · rintro ⟨K,b₀,F⟩
    refine ⟨2*(K+d),by positivity,?_⟩
    intro M
    filter_upwards [F M,H M] with v A B n a e
    exact (A n a e).move p b₀ (s.no_center _) a
      (by linarith only [p,q]) (fun i z ↦ B i (z.le.trans e))

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
