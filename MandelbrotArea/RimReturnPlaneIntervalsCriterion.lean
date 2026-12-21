module

public import MandelbrotArea.RimReturnPlaneIntervalsDistance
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
# A criterion using only signed derivative sums on disjoint intervals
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

/-- The interval criterion involves only the orbit of c. The sum
on [i,j) is penalized by the weights at i-1 and j-1, with weight
zero assigned to the artificial vertex before time zero. -/
@[expose] public def Cancellation (c : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 1 ≤ M ∧ ∀ n, ∀ I, Separate (n+1) I →
    ∑ t ∈ I, gain c M t ≤ ε*weights c n

/-- A single bounded approximate response at each tolerance. -/
@[expose] public def Coherent (c : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 1 ≤ M ∧ ∃ Y : ℕ → ℂ,
    (∀ i, ‖Y i‖ ≤ M) ∧ ∀ n, defect c Y n ≤ ε*weights c n

public theorem cancel_of_mean (s : InfiniteReturns c) (h : Mean c) : Cancellation c := by
  intro ε e
  obtain ⟨M,m,H⟩ := h ε e
  refine ⟨M,m,?_⟩
  intro n I A
  obtain ⟨Y,P,Q⟩ := H n
  exact (lower A _).trans ((necessary s P).trans Q)

public theorem single (s : InfiniteReturns c) (h : Cancellation c) : Coherent c := by
  intro ε e
  obtain ⟨M,m,H⟩ := h _ (half_pos e)
  obtain ⟨Y,P,Q⟩ := sufficient s (zero_le_one.trans m)
  refine ⟨2*M,by linarith only [m],Y,P,fun n ↦ ?_⟩
  linarith only [Q n,upper (H n)]

public theorem of_single (h : Coherent c) : Mean c := by
  intro ε e
  obtain ⟨M,m,Y,P,Q⟩ := h ε e
  exact ⟨M,m,fun n ↦ ⟨Y,fun i _ ↦ P i,Q n⟩⟩

public theorem criterion (s : InfiniteReturns c) : Mean c ↔ Cancellation c :=
  ⟨cancel_of_mean s,fun h ↦ of_single (single s h)⟩

public theorem coherent_iff (s : InfiniteReturns c) : Coherent c ↔ Mean c :=
  ⟨of_single,fun h ↦ single s (cancel_of_mean s h)⟩

public theorem clearance (s : InfiniteReturns c) (h : Cancellation c)
    (b : 1 ≤ B) (L : ℝ) :
    ∃ d > (0:ℝ), ∀ {k n : ℕ}, Shielded c k B → ‖critical k c‖ < d →
      n ≤ k → L*‖critical k c‖^2 < weights c n*proximity c n :=
  Response.far s ((criterion s).mpr h) b L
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
