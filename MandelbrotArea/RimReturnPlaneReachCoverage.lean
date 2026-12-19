module

public import MandelbrotArea.RimReturnPlaneReachNeutral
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
# Coverage from a single nonneutral collision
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
namespace Reach

open Duo
variable {σ₀ : ι → ℕ}

/-- A single collision witnessing a failure of asymptotic neutrality suffices.
The collision need not be the one used in the parameter estimate. -/
public theorem collision_coverage (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι), Trial c B T R N ε (κ₀ i))
    (g : Accumulation (postLimit (L:Filter ι) c κ₀) (clear (L:Filter ι) c κ₀))
    (d : 1 ≤ M) (e : 0 < η) (i : Isolated (clear (L:Filter ι) c κ₀) x)
    (u : Tendsto (fun v ↦ Moment.point c (κ₀ v) (ν₀ v)) (L:Filter ι) (𝓝 x))
    (v : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in (L:Filter ι), Shielded c (κ₀ l) B ∧
      Revisit c (κ₀ l) (ν₀ l) (σ₀ l) M η ε)
    (a : ¬ Tendsto (fun l ↦ ‖dyn c (σ₀ l) / dyn c (ν₀ l)‖) (L:Filter ι) (𝓝 1)) :
    Ample c := by
  by_contra h
  obtain ⟨G,r,_,q,y⟩ := necessary_neutral L s b d e g
    (fun _ j k ↦ necessary L s h b t p w k j) i u v
  apply a
  simpa only [q] using y.norm

/-- Under the geometric test, a slow collision in the interior either
proves coverage or produces an unstable neutral germ with an actual
sequence of colliding orbit positions and convergent derivative ratios. -/
public theorem interior_neutral {u : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u ε (κ₀ i))
    (g : Accumulation (postLimit (L:Filter ι) c κ₀) (clear (L:Filter ι) c κ₀)) :
    ∃ x : ℂ, ∃ G : ℂ → ℂ, ∃ r θ : ℝ, ∃ I J : ι → ℕ,
      x ≠ 0 ∧ Isolated (clear (L:Filter ι) c κ₀) x ∧ 0 < θ ∧
      Tendsto (fun v ↦ Moment.point c (κ₀ v) (I v)) (L:Filter ι) (𝓝 x) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι),
        Revisit c (κ₀ v) (I v) (J v) (T+1) θ ε) ∧
      LocalReturn (postLimit (L:Filter ι) c κ₀) x G r ∧ ‖deriv G 0‖ = 1 ∧
      Tendsto (fun v ↦ dyn c (J v) / dyn c (I v)) (L:Filter ι) (𝓝 (deriv G 0)) := by
  obtain ⟨θ,R₀,N,x,v,y,H⟩ := interior_focus L s b t e w
  have U := H.nonzero s b
  have a : 1 ≤ T+1 := by linarith only [t]
  obtain ⟨ρ,q,Q⟩ := Duo.isolated L U (half_pos y) (Duo.local_bound y H)
  have i : Isolated (clear (L:Filter ι) c κ₀) x :=
    ⟨H.missing,ρ,q,fun z m n ↦ Q z (dist_pos.mpr n) (mem_closedBall.mp m)⟩
  obtain ⟨I,J,V,A⟩ := H.indices
  obtain ⟨G,r,m,z,d⟩ := necessary_neutral (σ₀:=J) L s b a v g
    (fun _ j k ↦ interior_necessary L s h b t e p w k j) i V
    (fun _ l ↦ (A _ l).mono fun _ u ↦ ⟨u.1,u.2.1⟩)
  exact ⟨x,G,r,θ,I,J,U,i,v,V,fun _ l ↦ (A _ l).mono fun _ u ↦ u.2.1,m,z,d⟩

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
