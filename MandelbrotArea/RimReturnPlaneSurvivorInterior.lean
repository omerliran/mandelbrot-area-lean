module

public import MandelbrotArea.RimReturnPlaneSurvivorPaths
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
# A uniform excluded central disk on every surviving trajectory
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

/-- One central exclusion scale works at every unresolved point and for all
compact seeds. The time spent between successive visits is unrestricted. -/
public theorem interior_obstruction {u : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u ε (κ₀ i)) :
    ∃ x : ℂ, ∃ J : ι → ℕ, ∃ α : ℝ,
      x ≠ 0 ∧ Isolated (Reach.clear (L:Filter ι) c κ₀) x ∧ 0 < α ∧
      (∀ᶠ v in (L:Filter ι), J v ≤ κ₀ v) ∧
      Tendsto (fun v ↦ Moment.point c (κ₀ v) (J v)) (L:Filter ι) (𝓝 x) ∧
      ∀ S ⊆ Reach.clear (L:Filter ι) c κ₀, IsCompact S →
        ∃ W, PathBarrier (L:Filter ι) c κ₀ J α S W := by
  obtain ⟨θ,x,v,U,i,H⟩ := Delivery.timed L s b t e w
  obtain ⟨I,J,m,V⟩ := H.indices
  have a : 1 ≤ T+1 := by linarith only [t]
  have P : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in (L:Filter ι), Shielded c (κ₀ l) B ∧
      Revisit c (κ₀ l) (I l) (J l) (T+1) θ ε :=
    fun _ j ↦ (V _ j).mono fun _ o ↦ ⟨o.1,o.2.1⟩
  obtain ⟨D,δ,q,G⟩ := destination s b i m P
  obtain ⟨r,α,_,z,K,F⟩ := control s b a q G D i
  obtain ⟨_,ρ,r₀,X⟩ := i
  obtain ⟨β,d,y,A,d₀,Y⟩ := gate_exists s b a v r₀ z m P
  let E := closedBall x ρ \ ball x d
  have k : IsCompact E := (isCompact_closedBall x ρ).diff isOpen_ball
  have j : E ⊆ Reach.clear (L:Filter ι) c κ₀ := by
    intro l h
    exact X l h.1 fun f ↦ h.2 (f.symm ▸ mem_ball_self d₀)
  obtain ⟨d',N,a',Y'⟩ := InteriorTrial.reduce u s b t e p
  refine ⟨x,J,β,U,⟨H.missing,ρ,r₀,X⟩,y,G.mono (fun _ o ↦ o.2.1),D,?_⟩
  intro S S₀ S₁
  obtain ⟨W,f⟩ := Survivor.necessary L s h b t a' (N:=N) (fun _ o ↦ (w _ o).mono fun _ ↦ Y')
    (S₁.union ((isCompact_sphere x r).union k)) (union_subset S₀ (union_subset K j))
  have M := (inter_subset_inter (limiting A) Subset.rfl).trans (F f.toFlow (fun _ l ↦ Or.inr (Or.inl l)))
  have u₁ : E ⊆ W := fun _ l ↦ f.inside (Or.inr (Or.inr l))
  refine ⟨W,f.weaken subset_union_left,⟨E,u₁,k,Y⟩,M,?_⟩
  rintro z ⟨z₀,z₁⟩
  exact paths L s y k u₁ Y (fun l ↦ z₁ (M ⟨l,z₀⟩))
    (f.returns ⟨z₀,z₁⟩)

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
