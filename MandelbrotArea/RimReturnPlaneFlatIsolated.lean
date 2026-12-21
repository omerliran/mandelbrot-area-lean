module

public import MandelbrotArea.RimReturnPlaneFlatBarrier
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
# Transfer control from isolated collisions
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

/-- A single isolated collision gives the transfer bound at every
fixed test scale. Velocities are unrestricted. -/
public theorem isolated_law (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (i : Isolated (Reach.clear (L:Filter ι) c κ₀) x)
    (m : Tendsto (fun v ↦ Moment.point c (κ₀ v) (I₀ v)) (L:Filter ι) (𝓝 x))
    (P : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) :
    Polar.Law (L:Filter ι) c κ₀ B := by
  have v := (P 1 one_pos).mono fun _ y ↦ y.1
  have Q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε r
    obtain ⟨δ,d,W⟩ := automatic s b T η r
    filter_upwards [P _ d] with i H
    simpa only [dist_zero_right,norm_norm] using W H.1 H.2
  have C : Fine (L:Filter ι) c κ₀ B T η :=
    fun ε p ↦ (P _ p).mono fun _ a ↦ ⟨a.1,_,_,a.2⟩
  have g : Continuation.Lifts (L:Filter ι) c κ₀ := by
    rw [Continuation.Lifts,no_failures L s b t e C]
    exact isTotallyDisconnected_empty
  by_contra w
  obtain ⟨D,δ,q,G⟩ := destination s b i m P
  obtain ⟨r,α,_,z,K,F⟩ := Delivery.control s b t q G D i
  obtain ⟨_,ρ,r₀,X⟩ := i
  obtain ⟨β,d,y,A,d₀,Y⟩ := gate_exists s b t e r₀ z m P
  let E := closedBall x ρ \ ball x d
  have k : IsCompact E := (isCompact_closedBall x ρ).diff isOpen_ball
  have j : E ⊆ Reach.clear (L:Filter ι) c κ₀ := by
    intro l h
    exact X l h.1 fun f ↦ h.2 (f.symm ▸ mem_ball_self d₀)
  obtain ⟨W,f⟩ := barrier L s h b v Q w ((isCompact_sphere x r).union k) (union_subset K j)
  have M := (inter_subset_inter (limiting A) Subset.rfl).trans (F f.toFlow subset_union_left)
  have u₁ : E ⊆ W := fun _ l ↦ f.inside (Or.inr l)
  apply no_barrier L s b v Q g (σ₀:=J₁) (W:=W) (S:=E) _ y
  refine ⟨f.weaken subset_union_right,⟨E,u₁,k,Y⟩,M,?_⟩
  rintro z ⟨z₀,z₁⟩
  exact paths L s y k u₁ Y (fun l ↦ z₁ (M ⟨l,z₀⟩)) (f.returns ⟨z₀,z₁⟩)

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
