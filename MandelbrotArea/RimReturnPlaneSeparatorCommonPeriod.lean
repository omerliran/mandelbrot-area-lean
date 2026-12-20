module

public import MandelbrotArea.RimReturnPlaneSeparatorLastNear
public import MandelbrotArea.RimReturnPlaneSeparatorEitherCopy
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
# A time restriction on simultaneous quiet periods at an endpoint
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

open Extension
variable {y₀ : ℕ × ℂ} {y₁ : ι → ℕ × ℂ}

/-- The two visits share a return period. The earlier visit may be
taken in an arbitrarily small initial fraction of the endpoint time. -/
@[expose] public def CommonPeriod (c : ℂ) (k H N : ℕ) (α κ β ε : ℝ) : Prop :=
  ∃ i ≤ k, (N+1)*(i+1) ≤ k+1 ∧ ‖dyn c (i+1)‖ ≤ ε ∧
    dist (critical i c) (critical k c) ≤ ε*‖critical k c‖ ∧
    ∃ Q ∈ periods c k (α*‖critical k c‖) κ, N*Q < H ∧
      ∃ z, ∀ j, j = i ∨ j = k →
        Sweep.NearlyNeutral.Match c k N (α*‖critical k c‖) κ 1 ε j (Q,z) ∧
        Quiet c k j Q N β ε

public lemma reserve (p : 0 < δ) (g : 0 < β) (q : β < 1) :
    ∃ γ : ℝ, β ≤ γ ∧ 0 < γ ∧ γ < 1 ∧ 1 < γ*(1+δ) := by
  let x := (1+δ/2)/(1+δ)
  have W : 0 < 1+δ := by positivity
  have h : x < 1 := (div_lt_one W).mpr (by linarith only [p])
  refine ⟨max β x,le_max_left ..,g.trans_le (le_max_left ..),max_lt q h,?_⟩
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (le_max_right ..) W.le)
  unfold x
  rw [div_mul_cancel₀ _ W.ne']
  linarith only [p]

public lemma cap_passes (s : InfiniteReturns c) (I : i ≤ n) (x : 0 < β)
    (w : 1 < β*(1+δ)) (u : (1+δ)*proximity c k ≤ proximity c n)
    (h : Quiet c i i Q N β ε) : N*Q < k-i := by
  by_contra! e
  have D := (distance_lower h.clear).trans (proximity_mono c (by omega : k ≤ i+N*Q))
  have R := mul_lt_mul_of_pos_right w (proximity_pos s.exceptional_mem.2 k)
  linarith only [D,R,mul_le_mul_of_nonneg_left (u.trans (proximity_mono c I)) x.le]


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
