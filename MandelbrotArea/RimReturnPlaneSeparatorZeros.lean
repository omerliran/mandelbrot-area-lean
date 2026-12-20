module

public import MandelbrotArea.RimReturnPlaneSeparatorPair
public import MandelbrotArea.RimReturnPlaneSeparatorOmit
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
# Controlled preimages along the whole boundary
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
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

/-- Every boundary point of the locally bounded component carrying
a nonconstant limit is approximated by inverse images of zero with
uniformly bounded derivative. The bound can depend on the requested
accuracy and the boundary point. -/
public theorem boundary_zeros (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B)
    (t : ∀ᶠ i in (L:Filter ι), ν₀ i+1 ≤ κ₀ i)
    (p : SheetMap f (sheet (L:Filter ι) (segment c κ₀ ν₀ Z₁)))
    (v : ∀ z ∈ sheet (L:Filter ι) (segment c κ₀ ν₀ Z₁),
      Regular (L:Filter ι) (segment c κ₀ ν₀ Z₁) f z ∧
      Regular (L:Filter ι) (deriv ∘ segment c κ₀ ν₀ Z₁) (deriv f) z)
    (m : x ∈ frontier (sheet (L:Filter ι) (segment c κ₀ ν₀ Z₁))) (a : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in (L:Filter ι), ∃ w,
      segment c κ₀ ν₀ Z₁ i w = 0 ∧ dist w x < r ∧
      ‖deriv (segment c κ₀ ν₀ Z₁ i) w‖ ≤ C := by
  rw [p.op.frontier_eq] at m
  obtain ⟨E,e,k,H⟩ := target_near L s b h
  have R := half_pos a
  by_contra N
  refine m.2 (no_boundary p isOpen_ball
    (sheet_fills (entire _ _ _ _)) e k ?_ m.1 (mem_ball_self R))
  intro z j n y Q
  by_contra F
  obtain ⟨d,K,P,T,G⟩ := H y F
  obtain ⟨C,c₀,U⟩ := nearby_root s t P T G n Q v R
  apply N
  refine ⟨C,c₀,?_⟩
  filter_upwards [U] with i I
  obtain ⟨w,Y,W,A⟩ := I
  exact ⟨w,Y,by linarith only [dist_triangle w z x,W,mem_ball.mp j],A⟩

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
