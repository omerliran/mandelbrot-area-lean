module

public import MandelbrotArea.RimReturnPlaneContinuationBarrier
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
# Coverage when inverse-branch obstructions are totally disconnected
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


/-- Local liftability can fail on any totally disconnected subset of the
clear domain. No upper bounds on the durations of the returns are required. -/
public theorem coverage {u₀ : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u₀ ε (κ₀ i))
    (g : Lifts (L:Filter ι) c κ₀) : Ample c := by
  by_contra h
  obtain ⟨_,_,_,_,_,a,_,_,F⟩ := Survivor.interior_obstruction L s h b t e p w
  obtain ⟨_,f⟩ := F _ (empty_subset _) isCompact_empty
  have v := (Ultrafilter.frequently_iff_eventually.mp (w 1 one_pos)).mono fun _ i ↦ i.2.1
  have q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε r
    filter_upwards [Ultrafilter.frequently_iff_eventually.mp (w _ r)] with i j
    rw [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _)]
    exact j.1
  exact no_barrier L s b v q g f a

/-- Failure of coverage in an interior trial forces a connected nontrivial
family of persistent inverse-branch obstructions wholly inside the clear set. -/
public theorem connected_failures {u₀ : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u₀ ε (κ₀ i)) :
    ∃ S ⊆ failures (L:Filter ι) c κ₀, IsPreconnected S ∧ S.Nontrivial := by
  by_contra r
  apply h
  apply coverage L s b t e p w
  intro S i j
  exact fun x u y v ↦ Classical.byContradiction fun m ↦ r ⟨S,i,j,x,u,y,v,m⟩

/-- The obstruction has a nondegenerate compact connected subset bounded
away from every forbidden position. -/
public theorem continuum {u₀ : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u₀ ε (κ₀ i)) :
    ∃ S ⊆ failures (L:Filter ι) c κ₀, IsCompact S ∧ IsConnected S ∧ S.Nontrivial := by
  obtain ⟨S,i,j,x,u,y,v,n⟩ := connected_failures L s h b t e p w
  let U := (places (L:Filter ι) c κ₀)ᶜ
  have H : IsClosed U := (places_open _ _ s).isClosed_compl
  by_contra f
  apply n
  apply loose_separated H S _ j u v
  intro z a
  obtain ⟨r,r₀,K⟩ := nhds_basis_closedBall.mem_iff.mp (domain_open.mem_nhds (i a).1)
  refine ⟨(i a).2,ball z r,isOpen_ball,mem_ball_self r₀,?_⟩
  intro J m g x₀ d y₀ t
  by_contra F
  have A := closure_minimal (m.trans (inter_subset_inter_right _ ball_subset_closedBall))
    (H.inter isClosed_closedBall)
  apply f
  exact ⟨closure J,fun _ w ↦ ⟨K (A w).2,(A w).1⟩,
    (isCompact_closedBall z r).of_isClosed_subset isClosed_closure (A.trans inter_subset_right),
    ⟨⟨x₀,subset_closure d⟩,g.closure⟩,x₀,subset_closure d,y₀,subset_closure t,F⟩

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
