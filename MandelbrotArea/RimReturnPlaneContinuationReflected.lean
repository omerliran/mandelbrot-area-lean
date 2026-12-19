module

public import MandelbrotArea.RimReturnPlaneContinuationTransfer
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

public import MandelbrotArea.RimReturnPlaneContinuationExcept

/-!
# No identity germ with totally disconnected lifting failures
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
namespace Continuation
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}


/-- A single identity germ anywhere forces reflected identity limits on the
connected open set of liftable centers. Evenness then gives a contradiction. -/
public theorem no_identity (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (v : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B)
    (h : Lifts (L:Filter ι) c κ₀) : ¬IdentityAt (L:Filter ι) c κ₀ τ₁ o := by
  intro m
  let D := places (L:Filter ι) c κ₀
  let P := IdentityAt (L:Filter ι) c κ₀ τ₁
  have a : IsOpen D := places_open _ _ s
  have n : IsTotallyDisconnected Dᶜ := h.outside L s b v
  have J := exterior_connected a.isClosed_compl n
  have d := dense_outside n
  rw [compl_compl] at J d
  have M : (D ∩ {z | P z}).Nonempty := by
    obtain ⟨r,A,p,u,G,g,t⟩ := m
    obtain ⟨x,j,f⟩ := dense_iff_inter_open.mp d (ball o (r/32)) isOpen_ball
      ⟨o,mem_ball_self (by positivity)⟩
    exact ⟨x,f,spread_disk L s p p u g t j⟩
  have T (Q : Prop → Prop) : IsOpen (D ∩ {z | Q (P z)}) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨g,j⟩
    obtain ⟨r,p,U⟩ := transfer (τ₁:=τ₁) L s g
    filter_upwards [a.mem_nhds g,ball_mem_nhds x p] with y u t
    have E : P x ↔ P y := ⟨U _ (mem_ball_self p) _ t,U _ t _ (mem_ball_self p)⟩
    exact ⟨u,show Q (P y) from (congrArg Q (propext E)) ▸ (show Q (P x) from j)⟩
  have F : D ⊆ D ∩ {z | P z} := by
    apply J.subset_left_of_subset_union (T id) (T Not)
    · exact disjoint_left.mpr fun _ i j ↦ j.2 i.2
    · intro x g
      exact (em (P x)).imp (fun i ↦ ⟨g,i⟩) (fun i ↦ ⟨g,i⟩)
    exact ⟨M.choose,M.choose_spec.1,M.choose_spec⟩
  obtain ⟨x,l,y⟩ := dense_iff_inter_open.mp d ((fun x : ℂ ↦ -x) ⁻¹' D)
    (a.preimage continuous_neg) ⟨-M.choose,by simpa using M.choose_spec.1⟩
  have Z := opposite s (F y).2 (F l).2
  obtain ⟨r,p,E⟩ := (show x ∈ places (L:Filter ι) c κ₀ from y).1
  have X := p.trans_le E.exists.choose_spec.1
  simp [Z] at X

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
