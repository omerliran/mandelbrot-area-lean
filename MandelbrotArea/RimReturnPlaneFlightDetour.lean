module

public import MandelbrotArea.RimReturnPlaneFlightIslands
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
# Compact connected detours avoiding a totally disconnected set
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

/-- Excise one neighborhood, retaining the connected frontier as a detour.
The cover is only required at the points of the initial continuum in the obstacle. -/
public lemma detours {K : ι → Set ℂ} (k : ∀ i, IsCompact (K i))
    (g : ∀ i, IsPreconnected (frontier (K i))) (d : ∀ i, Disjoint (frontier (K i)) Z)
    (a : ∀ i, x ∉ K i) (b : ∀ i, y ∉ K i) (I : Finset ι)
    (p : IsCompact S) (s : IsPreconnected S) (m : x ∈ S) (n : y ∈ S)
    (h : S ∩ Z ⊆ ⋃ i ∈ I, interior (K i)) :
    ∃ U ⊆ Zᶜ, x ∈ U ∧ y ∈ U ∧ IsCompact U ∧ IsPreconnected U := by
  induction I using Finset.induction_on generalizing S with
  | empty =>
    refine ⟨S,fun z j f ↦ ?_,m,n,p,s⟩
    simpa using h ⟨j,f⟩
  | @insert i I _ ih =>
    have reduce (z : ℂ) (u : z ∈ S) (v : z ∈ Z) (w : z ∉ interior (K i)) :
        z ∈ ⋃ j ∈ I, interior (K j) := by
      obtain ⟨j,l,q⟩ := mem_iUnion₂.mp (h ⟨u,v⟩)
      rcases Finset.mem_insert.mp l with rfl|t
      · exact (w q).elim
      exact mem_iUnion₂.mpr ⟨j,t,q⟩
    by_cases f : (S ∩ K i).Nonempty
    · obtain ⟨z,j,l⟩ := ClusterPath.attach s m (a i) f
      have C := (k i).of_isClosed_subset isClosed_frontier (k i).isClosed.frontier_subset
      have T := ClusterPath.trim (s.union z j l (g i)) isOpen_interior.isClosed_compl (g i)
        (fun _ w ↦ ⟨Or.inr w,w.2⟩) (by
          rw [frontier_compl]
          exact inter_subset_right.trans frontier_interior_subset)
      refine ih ((p.union C).inter_right isOpen_interior.isClosed_compl) T
        ⟨Or.inl m,fun u ↦ a i (interior_subset u)⟩
        ⟨Or.inl n,fun u ↦ b i (interior_subset u)⟩ ?_
      rintro w ⟨⟨u|u,v⟩,q⟩
      · exact reduce w u q v
      exact (disjoint_left.mp (d i) u q).elim
    exact ih p s m n fun z j ↦ reduce z j.1 j.2 (fun u ↦ f ⟨z,j.1,interior_subset u⟩)

/-- Two points off a closed totally disconnected set lie on a common compact
continuum off the set. This also gives uniform clearance on the detour. -/
public theorem bypass (h : IsClosed Z) (t : IsTotallyDisconnected Z)
    (a : x ∉ Z) (b : y ∉ Z) :
    ∃ U ⊆ Zᶜ, x ∈ U ∧ y ∈ U ∧ IsCompact U ∧ IsPreconnected U := by
  have cut (z : Z) : ∃ K : Set ℂ, IsCompact K ∧ z.val ∈ interior K ∧
      IsPreconnected (frontier K) ∧ Disjoint (frontier K) Z ∧ x ∉ K ∧ y ∉ K := by
    have p : 0 < dist x z.val := dist_pos.mpr fun e ↦ a (e.symm ▸ z.property)
    have q : 0 < dist y z.val := dist_pos.mpr fun e ↦ b (e.symm ▸ z.property)
    obtain ⟨r,l,u⟩ := exists_between (lt_min p q)
    obtain ⟨K,k,m,i,g,d⟩ := surround h t z.val l
    exact ⟨K,k,m,g,d,fun f ↦ (u.trans_le (min_le_left _ _)).not_ge (i f),
      fun f ↦ (u.trans_le (min_le_right _ _)).not_ge (i f)⟩
  choose K k m g d u v using cut
  obtain ⟨I,w⟩ := ((isCompact_closedBall x (dist y x)).inter_right h).elim_finite_subcover
    (fun z ↦ interior (K z)) (fun _ ↦ isOpen_interior)
    (fun z j ↦ mem_iUnion.mpr ⟨⟨z,j.2⟩,m _⟩)
  exact detours k g d u v I (isCompact_closedBall _ _) (convex_closedBall _ _).isPreconnected
    (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl) w

public theorem exterior_connected (h : IsClosed Z) (t : IsTotallyDisconnected Z) :
    IsPreconnected Zᶜ := by
  apply isPreconnected_of_forall_pair
  intro x a y b
  obtain ⟨U,i,m,n,_,s⟩ := bypass h t a b
  exact ⟨U,i,m,n,s⟩

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
