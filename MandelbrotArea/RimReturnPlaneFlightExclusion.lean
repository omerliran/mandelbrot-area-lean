module

public import MandelbrotArea.RimReturnPlaneFlightTrace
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
# No normalized defect when the limiting critical orbit is totally disconnected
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
public theorem disconnected_exclusion (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {κ₀ : ι → ℕ} {Z₀ : ι → ℂ → ℂ} {V₁ P₀ : ι → ℂ}
      {M : ℝ},
      (∀ i, ‖critical (κ₀ i) c‖ < δ) → Tested c κ₀ (L:Filter ι) Z₀ B →
      Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0) →
      Holomorphic (L:Filter ι) (forms c κ₀ Z₀) (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)) →
      1 ≤ M → (∀ i, V₁ i ∈ patch c (κ₀ i) M) →
      (∀ i, P₀ i ∈ patch c (κ₀ i) (2*M)) →
      (∀ i, 1 ≤ ‖forms c κ₀ Z₀ i (P₀ i)‖) →
      (∀ i, ∀ z ∈ patch c (κ₀ i) (2*M), ‖forms c κ₀ Z₀ i z‖ ≤ 1) →
      IsTotallyDisconnected (postLimit (L:Filter ι) c κ₀) → False := by
  obtain ⟨δ,p,q⟩ := visible L s h b
  refine ⟨δ,p,?_⟩
  intro κ₀ Z₀ V₁ P₀ M d T i a y j m v w f
  have g := one_pos.trans_le y
  have W := Eventually.of_forall (f:=(L:Filter ι)) w
  have e := started L y W j
  have u := regular_extension a (e.mono inter_subset_right) (thin_frontier L s b T i f a y W)
  obtain ⟨x,_,r,o,A,B₀⟩ := q d T a (by positivity : 0 < 2*M) m v e
  obtain ⟨z,k,_,n⟩ := B₀ _ (half_pos o) (half_lt_self o)
  exact n (u (A (closedBall_subset_closedBall (half_lt_self o).le
    (sphere_subset_closedBall k))))

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
