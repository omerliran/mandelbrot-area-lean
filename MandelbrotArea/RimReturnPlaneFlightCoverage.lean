module

public import MandelbrotArea.RimReturnPlaneFlightLong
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
# Coverage using only a condition on returns beyond the shield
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
variable {β₀ : ℕ → ℂ}

@[expose] public def Slow (c : ℂ) (B T M R : ℝ) (J : ℕ) (Γ : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ k i j : ℕ, ∃ x : ℂ, ‖critical k c‖ < ε ∧ Shielded c k B ∧
    Late c k M Γ ∧ i < j ∧ j ≤ k ∧ ‖x‖ ≤ T ∧ (Moment.visits c k j x R).card ≤ J ∧
    dist (Moment.point c k i) x ≤ ε ∧ dist (Moment.point c k j) x ≤ ε ∧
    ∀ l ∈ Moment.visits c k j x R, ∀ n ∈ Moment.visits c k j x R, l < n →
      ‖velocity c l - velocity c n‖ ≤ ε*scaleRate c l n

public theorem coverage (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (m : 1 ≤ M) (q : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t)
    (p : 0 < R) (w : Duration.Slow c B T M R N Γ) : Ample c := by
  obtain ⟨Δ,h,F⟩ := promote s B q
  apply Exchange.coverage (N:=N) s b t m h p
  intro ε u
  obtain ⟨k,i,j,x,d,J,a,V⟩ := w ε u
  exact ⟨k,i,j,x,d,J,F J a,V⟩

public theorem estimate (s : InfiniteReturns c) (h : ¬Ample c) (b : 1 ≤ B) (p : 1 ≤ M)
    (q : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t) :
    ∃ r R : ℝ, 0 < r ∧ 2*M ≤ R ∧
    ∀ {k : ℕ} {F : ℂ → ℂ} {X : ℝ} {w : ℂ}, ‖critical k c‖ < r →
      Shielded c k B → Late c k M Γ → Budget c 0 F X → 0 ≤ X →
      AnalyticOnNhd ℂ (zoom (critical k c) F) (patch c k R) →
      w ∈ patch c k M → ‖zoom (critical k c) F w‖ ≤ R*X := by
  obtain ⟨Δ,u,F⟩ := promote s B q
  obtain ⟨r,R,y,t,V⟩ := Exchange.estimate s h b p u
  exact ⟨r,R,y,t,fun i j l ↦ V i j (F j l)⟩

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
