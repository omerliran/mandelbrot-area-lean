module

public import MandelbrotArea.RimReturnPlaneLagDirection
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
# Short balanced returns with prescribed accuracy at each radius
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
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

variable {C₁ : ι → ℂ} {a₁ D₁ : ι → ℝ} {L₀' : Ultrafilter ι}

open Sweep.NearlyNeutral
variable {l₀ b₁ l₁ : ℕ}

/-- The precision may depend on the inverse radius. The list of
periods does not depend on the requested precision or time factor. -/
public theorem flexible (t : 1 ≤ T) :
    ∃ κ : ℝ, ∃ N : ℕ, 0 < κ ∧ κ < 1 ∧
    (∀ {c : ℂ} {k : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c →
        (periods c k L κ).card < N) ∧
    ∀ (e : ℝ → ℝ), (∀ α > 0, α ≤ 1 → 0 < e α ∧ e α ≤ 1) →
      ∀ b : ℕ, ∃ θ : ℝ, 0 < θ ∧
        ∀ {c : ℂ} {l k : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c →
          0 < l → l ≤ k+1 → ‖dyn c l‖ ≤ θ → dist (critical l c) c ≤ T*L^2 →
            ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ i ≤ l, b*i ≤ l ∧ ∃ m,
              Balanced c k i m L (T+1) κ (e α) α ∧
              dist (critical m c) (critical l c) ≤ e α*L^2 := by
  let κ := 1/(32768*(T+1))
  have p : 0 < κ := by unfold κ; positivity
  have w : 32768*κ ≤ 1 := by unfold κ; field_simp; linarith only [t]
  have v : 1024*κ*(T+1) ≤ 1 := by unfold κ; field_simp; norm_num
  have r : κ < 1 := by linarith only [w]
  obtain ⟨N,G⟩ := Base.label_ceiling p r
  refine ⟨κ,N,p,r,fun H s ↦ G H s (fun q m ↦ mem_periods.mp m),?_⟩
  intro e u b
  obtain ⟨d,a,_,F⟩ := Sweep.NearlyNeutral.balanced t p w v u
  obtain ⟨θ,o,D⟩ := Sweep.Packet.fraction b t a
  refine ⟨θ,o,?_⟩
  intro c l k L H s y h z f
  obtain ⟨j,_,J,W,K,A⟩ := D H s y h z f
  obtain ⟨α,p₀,t₀,i,u₀,V⟩ := F H s (J.trans h) ⟨K,Sweep.Packet.first_le.trans A⟩ f
  exact ⟨α,p₀,t₀,i,u₀.trans J,(Nat.mul_le_mul_left _ u₀).trans W,V⟩

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
