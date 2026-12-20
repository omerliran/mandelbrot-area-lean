module

public import MandelbrotArea.RimReturnPlaneSeparatorZeros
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
# Uniformity on a bounded part of the boundary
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

/-- On any fixed bounded region the derivative cap can be chosen
simultaneously for all frontier points. -/
public theorem compact_zeros (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B)
    (t : ∀ᶠ i in (L:Filter ι), ν₀ i+1 ≤ κ₀ i)
    (p : SheetMap f (sheet (L:Filter ι) (segment c κ₀ ν₀ Z₁)))
    (v : ∀ z ∈ sheet (L:Filter ι) (segment c κ₀ ν₀ Z₁),
      Regular (L:Filter ι) (segment c κ₀ ν₀ Z₁) f z ∧
      Regular (L:Filter ι) (deriv ∘ segment c κ₀ ν₀ Z₁) (deriv f) z)
    (T : ℝ) (a : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in (L:Filter ι),
      ∀ x ∈ closedBall (0:ℂ) T ∩ frontier (sheet (L:Filter ι) (segment c κ₀ ν₀ Z₁)),
      ∃ w, segment c κ₀ ν₀ Z₁ i w = 0 ∧ dist w x < r ∧
        ‖deriv (segment c κ₀ ν₀ Z₁ i) w‖ ≤ C := by
  let F := segment c κ₀ ν₀ Z₁
  have P : IsCompact (closedBall (0:ℂ) T ∩ frontier (sheet (L:Filter ι) F)) :=
    (isCompact_closedBall _ _).inter_right isClosed_frontier
  apply P.induction_on (p:=fun U ↦ ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in (L:Filter ι), ∀ x ∈ U,
      ∃ w, F i w = 0 ∧ dist w x < r ∧ ‖deriv (F i) w‖ ≤ C)
  · exact ⟨1,one_pos,Eventually.of_forall fun _ _ j ↦ j.elim⟩
  · rintro U V e ⟨C,q,W⟩
    exact ⟨C,q,W.mono (fun _ j x u ↦ j _ (e u))⟩
  · rintro U V ⟨C,q,W⟩ ⟨D,d,X⟩
    refine ⟨max C D,lt_max_of_lt_left q,?_⟩
    filter_upwards [W,X] with i A B x j
    rcases j with z|z
    · obtain ⟨w,r₀,t₀,m⟩ := A x z
      exact ⟨w,r₀,t₀,m.trans (le_max_left ..)⟩
    obtain ⟨w,r₀,t₀,m⟩ := B x z
    exact ⟨w,r₀,t₀,m.trans (le_max_right ..)⟩
  intro x j
  obtain ⟨C,q,W⟩ := boundary_zeros L s b h t p v j.2 (half_pos a)
  refine ⟨ball x (r/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos a)),
    C,q,?_⟩
  filter_upwards [W] with i J y m
  obtain ⟨w,Y,H,G⟩ := J
  exact ⟨w,Y,by linarith only [dist_triangle_right w y x,H,mem_ball.mp m],G⟩

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
