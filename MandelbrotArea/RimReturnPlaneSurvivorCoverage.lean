module

public import MandelbrotArea.RimReturnPlaneSurvivorInterior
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
# Coverage tested only on points admitting recurrent avoiding paths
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
namespace Survivor
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

open Duo Delivery

/-- Remove points with a locally bounded number of visits before
landing, even if there is no bound on the landing times. -/
public theorem coverage (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι), Trial c B T R N ε (κ₀ i))
    (k : IsCompact S) (u : S ⊆ Reach.clear (L:Filter ι) c κ₀)
    (g : let D := Reach.clear (L:Filter ι) c κ₀
         let O := spread (L:Filter ι) c κ₀ S
         Test (spread (L:Filter ι) c κ₀ (O ∪ (D \ lives (L:Filter ι) c κ₀ O)))
           (postLimit (L:Filter ι) c κ₀) D) : Ample c := by
  by_contra h
  have v := (Ultrafilter.frequently_iff_eventually.mp (w 1 one_pos)).mono fun _ i ↦ i.2.1
  apply conflict s b v g
  intro K a d
  obtain ⟨W,F⟩ := Survivor.necessary L s h b t p w (d.union k) (union_subset a u)
  have H := F.toFlow.spread (subset_union_right.trans F.inside)
  refine ⟨W,(F.weaken subset_union_left).toFlow,F.toFlow.spread (union_subset H ?_)⟩
  rintro y ⟨j,e⟩
  exact Classical.byContradiction fun n ↦ e (lives.mono H (F.returns ⟨j,n⟩))

/-- A test involving only dynamics and planar geometry, with the
central disk and tube both forbidden throughout each tested path. -/
public theorem interior_coverage {u : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u ε (κ₀ i))
    (g : let D := Reach.clear (L:Filter ι) c κ₀
         ∀ x : ℂ, ∀ J : ι → ℕ, ∀ α : ℝ, x ≠ 0 → Isolated D x → 0 < α →
           (∀ᶠ v in (L:Filter ι), J v ≤ κ₀ v) →
           Tendsto (fun v ↦ Moment.point c (κ₀ v) (J v)) (L:Filter ι) (𝓝 x) →
           ∃ S ⊆ D, IsCompact S ∧
             let O := spread (L:Filter ι) c κ₀ (S ∪ (limitTube (L:Filter ι) c κ₀ J α ∩ D))
             Test (spread (L:Filter ι) c κ₀ (O ∪ (D \ remains (L:Filter ι) c κ₀ J α O)))
               (postLimit (L:Filter ι) c κ₀) D) : Ample c := by
  by_contra h
  obtain ⟨x,J,α,i,j,y,f,z,F⟩ := interior_obstruction L s h b t e p w
  obtain ⟨S,S₀,S₁,G⟩ := g x J α i j y f z
  have v := (Ultrafilter.frequently_iff_eventually.mp (w 1 one_pos)).mono fun _ i ↦ i.2.1
  apply conflict s b v G
  intro K a d
  obtain ⟨W,Q⟩ := F _ (union_subset a S₀) (d.union S₁)
  have H := Q.toFlow.spread (union_subset (subset_union_right.trans Q.inside) Q.regular)
  refine ⟨W,(Q.weaken subset_union_left).toFlow,Q.toFlow.spread (union_subset H ?_)⟩
  rintro o ⟨r,m⟩
  exact Classical.byContradiction fun n ↦ m (remains.mono H (Q.paths ⟨r,n⟩))

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
