module

public import MandelbrotArea.RimReturnPlaneSeparatorBoth
public import MandelbrotArea.TileGrowthMean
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
# Exponential growth and the distribution of diameters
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

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

open Renorm.Envelope.DiameterGrowth

/-- One cycle with sufficiently few large tiles rules out a fixed
fractional drop inside the indicated logarithmic window. -/
public theorem tile_clearance (s : InfiniteReturns c) (f : ¬Ample c) (l : 1 < L) :
    ∃ N : ℕ, ∃ t : ℝ, 0 < N ∧ 0 < t ∧
      ∀ {q : ℕ} {U V : Set ℂ}, Level c q U V → N ≤ q →
      N*(large c q U t).card ≤ q → ∀ {B δ : ℝ}, 1 ≤ B → 0 < δ → ∀ A : ℝ,
      ∀ᶠ k : ℕ in atTop, Shielded c k B → ∀ n, L^(n-k)*‖critical k c‖ ≤ A →
        proximity c k < (1+δ)*proximity c n := by
  obtain ⟨N,t,a,p,F⟩ := finite_test s l
  refine ⟨N,t,a,p,?_⟩
  intro q U V h v w B δ b d A
  exact forward_growth s f b d l A (by positivity) (F h v w)

/-- When there are infinitely many such drops, every sufficiently
large level has a positive proportion of large tiles, unless there is
coverage. -/
public theorem large_fraction (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (d : 0 < δ) (l : 1 < L)
    (w : ∃ᶠ k in atTop, Shielded c k B ∧ ∃ n, L^(n-k)*‖critical k c‖ ≤ A ∧
      (1+δ)*proximity c n ≤ proximity c k) :
    ∃ N : ℕ, ∃ t : ℝ, 0 < N ∧ 0 < t ∧
      ∀ {q : ℕ} {U V : Set ℂ}, Level c q U V → N ≤ q → q < N*(large c q U t).card := by
  obtain ⟨N,t,a,p,G⟩ := tile_clearance s f l
  refine ⟨N,t,a,p,?_⟩
  intro q U V h v
  by_contra! X
  obtain ⟨k,⟨K,n,M,D⟩,F⟩ := (w.and_eventually (G h v X b d A)).exists
  exact (F K n M).not_ge D

public theorem tile_coverage (s : InfiniteReturns c) (e : Infrequent c)
    (b : 1 ≤ B) (d : 0 < δ) (l : 1 < L)
    (w : ∃ᶠ k in atTop, Shielded c k B ∧ ∃ n, L^(n-k)*‖critical k c‖ ≤ A ∧
      (1+δ)*proximity c n ≤ proximity c k) : Ample c := by
  by_contra f
  obtain ⟨N,t,a,p,G⟩ := large_fraction s f b d l w
  obtain ⟨_,_,_,h,v,D⟩ := e N a t p
  exact (G h v).not_ge D


end WeakReturn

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
