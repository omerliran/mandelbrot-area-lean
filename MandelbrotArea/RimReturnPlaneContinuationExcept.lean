module

public import MandelbrotArea.RimReturnPlaneContinuationLaw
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
# Removal of arbitrary totally disconnected exceptional sets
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


public lemma places_open (l : Filter ι) (κ₀ : ι → ℕ) (s : InfiniteReturns c) :
    IsOpen (places l c κ₀) := by
  rw [isOpen_iff_mem_nhds]
  rintro o ⟨g,d,p,F⟩
  filter_upwards [domain_open.mem_nhds g,ball_mem_nhds o (half_pos p)] with y m j
  refine ⟨m,d/2,half_pos p,?_⟩
  intro a b
  filter_upwards [F a b] with i H u z n t x e f
  have h := norm_pos_iff.mpr (s.no_center (κ₀ i))
  have K : closedBall (u*y) (‖u‖*(d/2)) ⊆ closedBall (u*o) (‖u‖*d) := by
    apply closedBall_subset_closedBall'
    rw [dilate,← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [mem_ball.mp j]) h.le
  obtain ⟨G,A,Z⟩ := H z n t (K x) (K e) f
  exact ⟨G,recenter A (mul_pos h (half_pos p)) (by
    rw [dist_self,add_zero]; exact mul_le_mul_of_nonneg_left (half_le_self p.le) h.le),Z⟩

/-- A nontrivial connected part of a closed obstruction cannot disappear
on deleting countably many forbidden positions. -/
public theorem discard (h : IsClosed U) (o : IsOpen D) (d : Dᶜ.Countable)
    (t : IsTotallyDisconnected (D ∩ U)) : IsTotallyDisconnected U := by
  intro I j k
  by_cases q : I ⊆ Dᶜ
  · have a := add_countable (U:=Dᶜ) isClosed_empty isTotallyDisconnected_empty
      (d.mono sdiff_subset)
    exact a _ q k
  obtain ⟨x,m,g⟩ := not_subset.mp q
  have f (y : ℂ) (n : y ∈ I) : x = y := by
    by_contra b
    obtain ⟨r,p,s⟩ := Metric.isOpen_iff.mp o x (not_not.mp g)
    let R := min r (dist x y)
    have e := lt_min p (dist_pos.mpr b)
    have l : closedBall x (R/2) ⊆ D :=
      (closedBall_subset_ball ((half_lt_self e).trans_le (min_le_left _ _))).trans s
    have v : IsTotallyDisconnected (U ∩ closedBall x (R/2)) :=
      fun A z w ↦ t A (fun _ u ↦ ⟨l (z u).2,(z u).1⟩) w
    obtain ⟨K,a,u,i,_,w⟩ := surround (h.inter isClosed_closedBall) v x (half_pos e)
    have B : I ⊆ interior K ∪ Kᶜ := by
      intro z r
      by_cases Q : z ∈ K
      · left
        by_contra F
        exact disjoint_left.mp w ⟨subset_closure Q,F⟩ ⟨j r,i Q⟩
      exact Or.inr Q
    have F := k.subset_left_of_subset_union isOpen_interior a.isClosed.isOpen_compl
      (disjoint_left.mpr fun _ L M ↦ M (interior_subset L)) B ⟨x,m,u⟩
    have L := mem_closedBall.mp (i (interior_subset (F n)))
    rw [dist_comm] at L
    exact ((half_lt_self e).trans_le (min_le_right _ _)).not_ge L
  exact fun _ i _ a ↦ (f _ i).symm.trans (f _ a)

public lemma Lifts.outside (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (v : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B)
    (h : Lifts (L:Filter ι) c κ₀) :
    IsTotallyDisconnected (places (L:Filter ι) c κ₀)ᶜ :=
  discard (places_open _ _ s).isClosed_compl domain_open (initial_countable L s b v) h

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
