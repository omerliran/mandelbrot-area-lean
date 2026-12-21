module

public import MandelbrotArea.RimReturnPlaneMassCoverage
public import MandelbrotArea.SurgeryRootFloorTransported
public import MandelbrotArea.SurgeryRootFloorMassWindow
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

/-!
# Expansion forced by subsequent mass or a large signed sum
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

/-- When the first visit is followed by a sizeable partial sum,
there is a uniform gap above one for the derivative ratio. -/
public theorem peak_growth (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < η) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j : ℕ}, Shielded c k B → Revisit c k i j T η δ →
      ∀ l : ℕ, i ≤ l → l ≤ k → ε*weights c k ≤ ‖partialSum c (l+1)‖ →
        (1+δ)*‖dyn c i‖ ≤ ‖dyn c j‖ := by
  obtain ⟨R,_,N,u,_,H⟩ := peak_window s f b t p e
  obtain ⟨d,o,G⟩ := prefix_count s b t u N
  refine ⟨d,o,?_⟩
  intro k i j U V l a z X
  have L := V.first.le.trans V.last
  refine G U V.first V.last V.bounded (le_trans (Finset.card_le_card ?_)
    (H U L V.strong V.bounded ⟨l,a,z,X⟩).1) V.gap
  intro n y
  obtain ⟨I,J⟩ := mem_visits.mp y
  exact mem_visits.mpr ⟨I.trans L,J⟩

/-- The same conclusion follows if the mass after the first visit
is bounded below. This version is independent of coverage. -/
public theorem mass_growth (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < η) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j : ℕ}, Shielded c k B → Revisit c k i j T η δ →
      ε*weights c k ≤ weights c k-weights c i →
        (1+δ)*‖dyn c i‖ ≤ ‖dyn c j‖ := by
  obtain ⟨R,_,N,u,_,H⟩ := mass_window b t p e
  obtain ⟨d,o,G⟩ := prefix_count s b t u N
  refine ⟨d,o,?_⟩
  intro k i j U V X
  have L := V.first.le.trans V.last
  refine G U V.first V.last V.bounded (le_trans (Finset.card_le_card ?_)
    (H s U L V.strong V.bounded X).1) V.gap
  intro n y
  obtain ⟨I,J⟩ := mem_visits.mp y
  exact mem_visits.mpr ⟨I.trans L,J⟩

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
