module

public import MandelbrotArea.RimReturnPlaneFlightContact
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
# Only finitely many slow limit positions in compact regions with uniform lifts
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
variable {eligible : ℂ → ℝ → ℕ → Prop} {allowed : ℕ → ℕ → Prop}

public theorem finite_contacts (L : Ultrafilter ι) (s : InfiniteReturns c) (T₀ : Separated c eligible allowed)
    (h : ∀ o : ℂ, d ≤ ‖o‖ → ∀ᶠ i in (L:Filter ι), eligible o d (κ₀ i)) (p : 0 < d)
    (a : IsCompact E) (q : ∀ z ∈ E, d ≤ ‖z‖) :
    {z ∈ E | contact (L:Filter ι) c κ₀ allowed d z}.Finite := by
  let V := fun x : E ↦ ball x.val (d/128)
  have v : E ⊆ ⋃ x : E, V x := fun z m ↦ mem_iUnion.mpr
    ⟨⟨z,m⟩,mem_ball_self (by positivity)⟩
  obtain ⟨S,U⟩ := a.elim_finite_subcover V (fun _ ↦ isOpen_ball) v
  let D := fun x : E ↦ Target x.val d ''
    fixedSet (L:Filter ι) c κ₀ allowed x.val d (size x.val d)
  have A (x : E) : (D x).Finite := by
    obtain ⟨r,e⟩ := size_target x.val p
    exact (Duration.finite T₀ (h _ (q _ x.property)) p (q _ x.property) r e).image _
  refine (S.finite_toSet.biUnion (fun x _ ↦ A x)).subset ?_
  rintro z ⟨i,j⟩
  obtain ⟨x,y,m⟩ := mem_iUnion₂.mp (U i)
  exact mem_iUnion₂.mpr ⟨x,y,_,at_contact L s p (q _ x.property) (mem_ball.mp m) j,
    target_unit _ _ p⟩

public theorem distances (L : Ultrafilter ι) (s : InfiniteReturns c) (T₀ : Separated c eligible allowed)
    (h : ∀ o : ℂ, d ≤ ‖o‖ → ∀ᶠ i in (L:Filter ι), eligible o d (κ₀ i)) (p : 0 < d)
    (x : ℂ) (T : ℝ) :
    {r : ℝ | ∃ z : ℂ, d ≤ ‖z‖ ∧ ‖z‖ ≤ T ∧ dist z x = r ∧
      contact (L:Filter ι) c κ₀ allowed d z}.Finite := by
  let E := closedBall (0:ℂ) T ∩ {z : ℂ | d ≤ ‖z‖}
  have e : IsCompact E :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  refine ((finite_contacts L s T₀ h p e (fun z m ↦ m.2)).image (fun z ↦ dist z x)).subset ?_
  rintro r ⟨z,t,y,v,g⟩
  exact ⟨z,⟨⟨mem_closedBall_zero_iff.mpr y,t⟩,g⟩,v⟩

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
