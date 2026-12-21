module

public import MandelbrotArea.RimReturnPlaneFlatIsolated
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
# Velocity independent transfer control for expanding pairs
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

/-- A count in one fixed neighborhood gives the polar law. -/
public theorem counted (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < R)
    (H : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B ∧
      Revisit c (κ₀ i) (I₀ i) (J₁ i) T η ε)
    (V : ∀ᶠ i in (L:Filter ι),
      (Moment.visits c (κ₀ i) (κ₀ i) (Moment.point c (κ₀ i) (I₀ i)) R).card ≤ N) :
    Polar.Law (L:Filter ι) c κ₀ B := by
  let X := fun i ↦ Moment.point c (κ₀ i) (I₀ i)
  have W : closedBall (0:ℂ) T ∈ L.map X :=
    Ultrafilter.mem_map.mpr ((H 1 one_pos).mono fun _ a ↦ mem_closedBall_zero_iff.mpr a.2.bounded)
  obtain ⟨x,_,g⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ W
  rw [Ultrafilter.coe_map] at g
  have v : Tendsto X (L:Filter ι) (𝓝 x) := g
  have F : Focused (L:Filter ι) c κ₀ B T η
      (fun k i ↦ (Moment.visits c k k (Moment.point c k i) R).card ≤ N) x := by
    intro ε y
    filter_upwards [H ε y,v.eventually (closedBall_mem_nhds x y),V] with n Z M U
    exact ⟨Z.1,I₀ n,J₁ n,Z.2,U,mem_closedBall.mp M⟩
  obtain ⟨ρ,u,J⟩ := Duo.isolated L (F.nonzero s b) (half_pos p) (Duo.local_bound p F)
  exact isolated_law L s h b t e ⟨F.missing,ρ,u,
    fun _ l d ↦ J _ (dist_pos.mpr d) (mem_closedBall.mp l)⟩ v H

/-- Every expanding collision supplies the transfer bound, independently
of the parameter velocity of that pair or of any other pair. -/
public theorem expanding (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (r : 1 < A)
    (H : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B ∧
      Revisit c (κ₀ i) (I₀ i) (J₁ i) T η ε)
    (V : ∀ᶠ i in (L:Filter ι), A*‖dyn c (I₀ i)‖ ≤ ‖dyn c (J₁ i)‖) :
    Polar.Law (L:Filter ι) c κ₀ B := by
  obtain ⟨d,M,p,F⟩ := expanding_count s b t e r
  apply counted L s h b t e p H (N:=M)
  filter_upwards [H _ p,V] with i Z U
  exact F Z.1 Z.2 U

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
