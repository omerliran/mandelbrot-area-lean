module

public import MandelbrotArea.RimReturnPlaneSeparatorDistance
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
# A uniform bound through the larger of the two pieces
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

/-- The distance estimate is uniform over all controlled earlier
marks at a fixed scale and all admissible intermediate cutoffs. -/
public theorem Portion.uniform (s : InfiniteReturns c) (f : ¬Ample c)
    (d₀ : 0 < δ) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ i m n, Portion c k i m B T η →
      i ≤ n → m ≤ n → n < k →
        proximity c n < (1+δ)*proximity c k := by
  by_contra! h
  have V := frequently_atTop.mp h
  choose κ g w using V
  choose I ν J a r y l P using w
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have H : Tendsto J (L:Filter ℕ) atTop := by
    apply Tendsto.mono_left _ (Ultrafilter.of_le _)
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [eventually_ge_atTop (2*n+1)] with i h
    have := (a i).time
    have := g i
    have := r i
    have := y i
    omega
  obtain ⟨i,z⟩ := (Portion.distance L s f d₀ b t e H (Eventually.of_forall a)
    (Eventually.of_forall fun i ↦ ⟨r i,y i,l i⟩)).exists
  exact z.not_ge (P i)

public theorem uniform (s : InfiniteReturns c) (f : ¬Ample c)
    (d₀ : 0 < δ) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ i m n, Ends c k i m B T η →
      i ≤ n → m ≤ n → n < k →
        proximity c n < (1+δ)*proximity c k := by
  obtain ⟨d,p,H⟩ := portions s b t e
  filter_upwards [Portion.uniform s f d₀ b t p] with k G i m n w
  exact G i m n (H w)

/-- The natural cutoff is the larger of the prefix length and the
remaining length, both indexed from zero. -/
public theorem larger (s : InfiniteReturns c) (f : ¬Ample c)
    (d₀ : 0 < δ) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ i m, Ends c k i m B T η →
      proximity c (max i m) < (1+δ)*proximity c k := by
  filter_upwards [uniform s f d₀ b t e] with k G i m w
  have := w.time
  exact G _ _ _ w (le_max_left ..) (le_max_right ..) (by omega)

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
