module

public import MandelbrotArea.RimReturnPlaneFlightDimension
public import MandelbrotArea.RescaleClusterBand
public import MandelbrotArea.EscapingRegions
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
# Arbitrarily small connected barriers around totally disconnected sets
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
open Rescaling.Span

variable {Z : Set ℂ}

/-- The closed part of the exceptional set near the center can be put inside an open
neighborhood whose entire boundary misses the exceptional set. -/
public lemma cut_open (h : IsClosed Z) (t : IsTotallyDisconnected Z) (x : ℂ) (p : 0 < r) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ closure V ⊆ ball x r ∧ closure V ∩ Z ⊆ V := by
  by_cases m : x ∈ Z
  · let := h.locallyCompactSpace
    let : TotallyDisconnectedSpace Z := totallyDisconnectedSpace_subtype_iff.mpr t
    obtain ⟨U,k,u,b⟩ := exists_isClopen_mem_of_isOpen
      (isOpen_ball.preimage (continuous_subtype_val (p := (· ∈ Z))))
      (show (⟨x,m⟩ : Z) ∈ Subtype.val ⁻¹' ball x r from mem_ball_self p)
    obtain ⟨W,w,e⟩ := isOpen_induced_iff.mp k.2
    obtain ⟨V,o,i,l⟩ := normal_exists_closure_subset
      (h.isClosedMap_subtype_val _ k.1) (w.inter isOpen_ball)
      (show Subtype.val '' U ⊆ W ∩ ball x r by
        rintro _ ⟨y,j,rfl⟩
        exact ⟨show y ∈ Subtype.val ⁻¹' W by rwa [e],b j⟩)
    refine ⟨V,o,i ⟨_,u,rfl⟩,l.trans inter_subset_right,?_⟩
    rintro y ⟨j,q⟩
    exact i ⟨⟨y,q⟩,e ▸ (show (⟨y,q⟩ : Z) ∈ Subtype.val ⁻¹' W from (l j).1),rfl⟩
  obtain ⟨V,o,i,l⟩ := normal_exists_closure_subset isClosed_singleton
    (h.isOpen_compl.inter isOpen_ball) (singleton_subset_iff.mpr
      (show x ∈ Zᶜ ∩ ball x r from ⟨m,mem_ball_self p⟩))
  exact ⟨V,o,i rfl,l.trans inter_subset_right,fun _ j ↦ ((l j.1).1 j.2).elim⟩

/-- A compact neighborhood with connected frontier missing the whole closed set.
There is no bound on its Hausdorff dimension and no circular clearance hypothesis. -/
public theorem surround (h : IsClosed Z) (t : IsTotallyDisconnected Z) (x : ℂ) (p : 0 < r) :
    ∃ K : Set ℂ, IsCompact K ∧ x ∈ interior K ∧ K ⊆ closedBall x r ∧
      IsPreconnected (frontier K) ∧ Disjoint (frontier K) Z := by
  obtain ⟨V,o,m,l,i⟩ := cut_open h t x p
  let D := connectedComponentIn V x
  have d : D ⊆ V := connectedComponentIn_subset _ _
  have b : closure D ⊆ closedBall x r :=
    ((closure_mono d).trans l).trans ball_subset_closedBall
  have a : IsCompact (closure D) := (isCompact_closedBall x r).of_isClosed_subset
    isClosed_closure b
  have q : D ⊆ solid (closure D) := subset_closure.trans (Envelope.subset _)
  refine ⟨solid (closure D),Envelope.compact a,
    interior_maximal q o.connectedComponentIn (mem_connectedComponentIn m),?_,
    ClusterPath.shell a isPreconnected_connectedComponentIn.closure,disjoint_left.mpr ?_⟩
  · intro z j
    rw [mem_closedBall,dist_eq_norm]
    exact j (fun v ↦ v - x) (differentiable_id.sub (differentiable_const _)) r p.le
      fun _ k ↦ by rw [← dist_eq_norm]; exact b k
  · intro z j f
    have v := Envelope.rim isClosed_closure j
    have w : z ∈ frontier (closure D) :=
      ⟨subset_closure v,fun u ↦ j.2 (interior_mono (Envelope.subset _) u)⟩
    exact disjoint_left.mp (Separation.frontier_piece o) (frontier_closure_subset w)
      (i ⟨closure_mono d v,f⟩)

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
