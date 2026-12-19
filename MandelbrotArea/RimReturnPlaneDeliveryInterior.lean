module

public import MandelbrotArea.RimReturnPlaneDeliveryOne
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
# The surviving obstruction lies beyond a long orbit segment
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
namespace Delivery
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

open Duo

/-- Failure in the interior case forces one and the same family of
long segments and tube for every compact seed. -/
public theorem obstruction {u : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u ε (κ₀ i)) :
    ∃ x : ℂ, ∃ J : ι → ℕ, ∃ α : ℝ,
      x ≠ 0 ∧ Isolated (Reach.clear (L:Filter ι) c κ₀) x ∧ 0 < α ∧
      (∀ᶠ v in (L:Filter ι), J v ≤ κ₀ v) ∧
      Tendsto (fun v ↦ Moment.point c (κ₀ v) (J v)) (L:Filter ι) (𝓝 x) ∧
      (∀ ρ : ℝ, 0 < ρ → ∃ τ₁ : ι → ℕ, ∃ y ∈ Reach.clear (L:Filter ι) c κ₀,
        long (L:Filter ι) κ₀ τ₁ ∧
        segment (L:Filter ι) c κ₀ τ₁ ⊆ limitTube (L:Filter ι) c κ₀ J α ∧
        y ∈ segment (L:Filter ι) c κ₀ τ₁ ∧ 0 < dist y x ∧ dist y x < ρ ∧
        Tendsto (fun v ↦ Moment.point c (κ₀ v) (τ₁ v)) (L:Filter ι) (𝓝 y)) ∧
      ∀ S ⊆ Reach.clear (L:Filter ι) c κ₀, IsCompact S →
        ∃ W, Flow (L:Filter ι) c κ₀ S W ∧
          limitTube (L:Filter ι) c κ₀ J α ∩ Reach.clear (L:Filter ι) c κ₀ ⊆ W ∧
          ∀ y : ℂ, Isolated (Reach.clear (L:Filter ι) c κ₀) y →
            ∃ d : ℝ, 0 < d ∧ closedBall y d \ {y} ⊆ W := by
  obtain ⟨θ,x,v,U,i,H⟩ := timed L s b t e w
  obtain ⟨I,J,m,V⟩ := H.indices
  have a : 1 ≤ T+1 := by linarith only [t]
  obtain ⟨D,δ,q,G⟩ := destination s b i m (σ₀:=J) (T:=T+1) (η:=θ)
    (fun _ j ↦ (V _ j).mono fun _ o ↦ ⟨o.1,o.2.1⟩)
  obtain ⟨r,α,r₀,z,K,F⟩ := control s b a q G D i
  obtain ⟨r₁,_,K₁,F₁⟩ := Delivery.one L s b a v H i
  obtain ⟨d,N,y,Y⟩ := InteriorTrial.reduce u s b t e p
  refine ⟨x,J,α,U,i,z,G.mono (fun _ o ↦ o.2.1),D,
    fun _ l ↦ hit L s b a v z i m V l,?_⟩
  intro S S₀ S₁
  obtain ⟨W,f⟩ := necessary L s h b t y (N:=N) (fun _ o ↦ (w _ o).mono fun _ ↦ Y)
    (S₁.union ((isCompact_sphere x r).union (isCompact_sphere x r₁)))
    (union_subset S₀ (union_subset K K₁))
  refine ⟨W,f.weaken subset_union_left,F f (fun _ j ↦ Or.inr (Or.inl j)),?_⟩
  intro y j
  obtain ⟨ρ,q,E⟩ := F₁ y j
  exact ⟨ρ,q,E f (fun _ a ↦ Or.inr (Or.inr a))⟩

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
