module

public import MandelbrotArea.RimReturnPlaneOrderedUnion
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
# Lifting failures outside every region of identity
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

/-- A lifting failure for which no sequence of times gives identity
on a whole neighborhood. -/
@[expose] public def residual (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) :=
  Reach.clear l c κ₀ \ (places l c κ₀ ∪ reversible l c κ₀)

/-- A return tending to the identity is impossible if all other
failures are totally disconnected. -/
public theorem no_residual (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (v : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B)
    (h : IsTotallyDisconnected (residual (L:Filter ι) c κ₀)) :
    reversible (L:Filter ι) c κ₀ = ∅ := by
  let P := reversible (L:Filter ι) c κ₀
  let D := places (L:Filter ι) c κ₀ ∪ P
  have a : IsOpen D := (places_open _ _ s).union (reversible_open L s _)
  have n : IsTotallyDisconnected Dᶜ :=
    discard a.isClosed_compl domain_open (initial_countable L s b v) h
  have J := exterior_connected a.isClosed_compl n
  have d := dense_outside n
  rw [compl_compl] at J d
  apply eq_empty_of_forall_notMem
  intro o m
  have F := constant_on L s a J Subset.rfl ⟨o,Or.inr m,m⟩
  obtain ⟨y,i,j⟩ := dense_iff_inter_open.mp d ({0}ᶜ : Set ℂ) isClosed_singleton.isOpen_compl
    ⟨1,one_ne_zero⟩
  have e : y ≠ 0 := i
  have E : IsOpen ((fun x : ℂ ↦ -x) ⁻¹' D \ {0}) :=
    (a.preimage continuous_neg).sdiff isClosed_singleton
  have m₁ : -y ∈ (fun x : ℂ ↦ -x) ⁻¹' D \ {0} :=
    ⟨by simpa using (show y ∈ D from j),show -y ≠ 0 by simpa using e⟩
  obtain ⟨x,⟨l,y⟩,z⟩ := dense_iff_inter_open.mp d _ E ⟨-y,m₁⟩
  obtain ⟨_,q⟩ := F z
  obtain ⟨_,f⟩ := F l
  exact y (opposite_times s q f)

/-- The remaining geometric test asks only about failures which
exclude every sequence of local identity returns. -/
public theorem residual_coverage (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      Trial c B T R N ε (κ₀ i))
    (h : IsTotallyDisconnected (residual (L:Filter ι) c κ₀)) : Ample c := by
  have v := (Ultrafilter.frequently_iff_eventually.mp (w 1 one_pos)).mono fun _ i ↦ i.2.1
  have e := no_residual L s b v h
  unfold residual at h
  rw [e,union_empty] at h
  exact trial_lifts L s b t p w h

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
