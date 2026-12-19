module

public import MandelbrotArea.RimReturnPlaneReachAll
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
# Assembling local puncture estimates by compactness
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

public theorem Wall.not_thin (h : Wall l c κ₀ S W) :
    ¬IsTotallyDisconnected (frontier W) := by
  intro t
  obtain ⟨x,m,i⟩ := h.meets
  have e : W.Nonempty := by
    by_contra! a
    rw [a,frontier_empty] at i
    exact i.elim
  obtain ⟨r,p,q⟩ := Metric.isOpen_iff.mp domain_open _ m
  obtain ⟨K,k,v,b,_,w⟩ := surround isClosed_frontier t x (half_pos p)
  have J : K ⊆ clear l c κ₀ :=
    b.trans ((closedBall_subset_ball (half_lt_self p)).trans q)
  rw [h.opened.frontier_eq] at i
  exact i.2 (h.maximum K J k
    ((show frontier K ⊆ (frontier W)ᶜ from fun _ a ↦ disjoint_left.mp w a).trans
      (fills_outside h.opened e t)) v)

public lemma thin_ball (h : Wall l c κ₀ S W)
    (a : ∀ z : ℂ, 0 < dist z x → dist z x ≤ r → z ∈ W) :
    ball x r ⊆ loose (frontier W) := by
  have s : ∀ z ∈ frontier W ∩ ball x r, z = x := by
    rintro z ⟨b,d⟩
    by_contra g
    rw [h.opened.frontier_eq] at b
    exact b.2 (a z (dist_pos.mpr g) (mem_ball.mp d).le)
  intro y e
  refine ⟨ball x r,isOpen_ball,e,?_⟩
  exact fun _ j _ _ m _ n ↦ (s _ (j m)).trans (s _ (j n)).symm

/-- A single compact starting set works for all the isolated points that
need to be treated, even if the whole set of punctures is infinite. -/
public theorem collect (k : IsCompact U)
    (v : ∀ x ∈ U, x ∉ clear l c κ₀ → filled l c κ₀ x) :
    ∃ K ⊆ clear l c κ₀, IsCompact K ∧
      ∀ {S W}, Wall l c κ₀ S W → K ⊆ S → U ⊆ loose (frontier W) := by
  let P := fun E : Set ℂ ↦ ∃ K ⊆ clear l c κ₀, IsCompact K ∧
    ∀ {S W}, Wall l c κ₀ S W → K ⊆ S → E ⊆ loose (frontier W)
  apply k.induction_on (p:=P)
  · exact ⟨∅,empty_subset _,isCompact_empty,fun _ _ ↦ empty_subset _⟩
  · rintro E F g ⟨K,j,k,p⟩
    exact ⟨K,j,k,fun h e ↦ g.trans (p h e)⟩
  · rintro E F ⟨K,j,k,p⟩ ⟨J,a,b,q⟩
    refine ⟨K ∪ J,union_subset j a,k.union b,?_⟩
    intro S W h e
    exact union_subset (p h (union_subset_iff.mp e).1) (q h (union_subset_iff.mp e).2)
  intro x m
  have u : filled l c κ₀ x := by
    by_cases d : x ∈ clear l c κ₀
    · obtain ⟨r,y,f⟩ := Metric.isOpen_iff.mp domain_open _ d
      refine ⟨closedBall x (r/2),(closedBall_subset_ball (half_lt_self y)).trans f,
        isCompact_closedBall _ _,r/2,half_pos y,?_⟩
      intro S W h j z _ g
      exact h.inside (j (mem_closedBall.mpr g))
    exact v x m d
  obtain ⟨K,i,g,r,p,q⟩ := u
  exact ⟨ball x r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x p),K,i,g,
    fun h f ↦ thin_ball h (q h f)⟩

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
