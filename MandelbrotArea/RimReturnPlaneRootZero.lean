module

public import MandelbrotArea.RimReturnPlaneRootTotal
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
# A central test chart without orbit cuts at the terminal time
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- When the chart includes zero, use zero itself as test point.
Every cut has a strictly earlier omitted preimage, and the shifted
test point has no positive visit before landing. -/
public theorem zero_chart (a : 0 < α) (p : 0 < r) (l : r < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ {c z u : ℂ} {n : ℕ} {R : ℝ} {χ : ℂ → ℂ},
      c ∉ attracting → u ≠ 0 → 0 < R → R ≤ D*‖u‖ →
      Univalent.Sheet χ → MapsTo χ Renorm.disk (ball 0 R) → 0 ∈ χ '' ball 0 r →
      Continuation.Avoid c u z n α → 0 < n → (quad c)^[n] z = χ 0 →
      ∃ G, Lift c G (χ 0) n (‖deriv χ 0‖/8) ∧ G (χ 0) = z := by
  obtain ⟨t,ε,_,q,e,d,Y⟩ := compact_cover p l
  let τ := max (1/2) t
  have h₀ : 1/2 ≤ τ := le_max_left ..
  have o : τ < 1 := max_lt (by norm_num) q
  obtain ⟨δ,A,v,A₀,F⟩ := universal_separation a h₀ o
  obtain ⟨L,L₀,Z⟩ := universal_total v
    (by have := sub_pos.mpr o; positivity : 0 < (8/(1-τ))^2) e
  refine ⟨_,lt_min A₀ L₀,?_⟩
  rintro c z u n R χ s h P Q H j ⟨w,I,W⟩ U N E
  rw [min_mul_of_nonneg _ _ (norm_nonneg _),le_min_iff] at Q
  have M : Ready c 0 z χ (ball 0 R) u n R τ ε δ := by
    refine ⟨j,h₀,o,d,?_,F s P Q.1 j U,
      fun T ↦ Z s h P Q.2 T,v⟩
    intro φ g m
    obtain ⟨x,f,y⟩ := Y g m I
    exact ⟨x,(mem_ball_zero_iff.mp f).le.trans (le_max_right ..),(congrArg χ y).trans W⟩
  exact M.lift H P Subset.rfl N E
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
