module

public import MandelbrotArea.RimReturnPlaneNoPair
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
# Eventual local boundedness of the normalized forward maps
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
@[expose] public def BoundedOn (l : Filter ι) (Y : ι → ℂ → ℂ) (S : Set ℂ) :=
  ∃ B : ℝ, ∀ᶠ i in l, ∀ z ∈ S, ‖Y i z‖ ≤ B

@[expose] public def regularSet (l : Filter ι) (Y : ι → ℂ → ℂ) : Set ℂ :=
  {z | ∃ S ∈ 𝓝 z, BoundedOn l Y S}

@[expose] public def sheet (l : Filter ι) (Y : ι → ℂ → ℂ) :=
  connectedComponentIn (regularSet l Y) 0

public lemma BoundedOn.mono (h : BoundedOn l Y S) (m : D ⊆ S) : BoundedOn l Y D := by
  obtain ⟨B,t⟩ := h
  exact ⟨B,t.mono fun _ g z a ↦ g _ (m a)⟩

public lemma BoundedOn.union (h : BoundedOn l Y S) (j : BoundedOn l Y D) :
    BoundedOn l Y (S ∪ D) := by
  obtain ⟨B,t⟩ := h
  obtain ⟨C,v⟩ := j
  refine ⟨max B C,?_⟩
  filter_upwards [t,v] with i t v z e
  exact e.elim (fun m ↦ (t z m).trans (le_max_left _ _)) (fun m ↦ (v z m).trans (le_max_right _ _))

public lemma BoundedOn.inside (h : BoundedOn l Y S) (o : IsOpen S) :
    S ⊆ regularSet l Y := fun _ m ↦ ⟨S,o.mem_nhds m,h⟩

public lemma regularSet_open : IsOpen (regularSet l Y) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨S,m,h⟩
  exact mem_of_superset (interior_mem_nhds.mpr m) ((h.mono interior_subset).inside isOpen_interior)

public lemma sheet_open : IsOpen (sheet l Y) := regularSet_open.connectedComponentIn

public lemma sheet_sub : sheet l Y ⊆ regularSet l Y := connectedComponentIn_subset _ _

public lemma sheet_reach (c : IsPreconnected S) (j : x ∈ S) (m : x ∈ sheet l Y)
    (s : S ⊆ regularSet l Y) : S ⊆ sheet l Y := by
  unfold sheet
  rw [connectedComponentIn_eq m]
  exact c.subset_connectedComponentIn j s

public lemma BoundedOn.compact (k : IsCompact S) (j : S ⊆ regularSet l Y) :
    BoundedOn l Y S := by
  refine k.induction_on (p:=BoundedOn l Y) ⟨0,Eventually.of_forall (by simp)⟩
    (fun _ _ m t ↦ t.mono m) (fun _ _ h b ↦ h.union b) ?_
  intro x a
  obtain ⟨T,m,g⟩ := j a
  exact ⟨T,mem_nhdsWithin_of_mem_nhds m,g⟩

public lemma bounded_of_limit
    (v : Tendsto (fun p : ι × ℂ ↦ Y p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 y)) :
    x ∈ regularSet l Y := by
  obtain ⟨A,b,G,c,k⟩ := eventually_prod_iff.mp
    (v.norm.eventually (gt_mem_nhds (lt_add_one ‖y‖)))
  exact ⟨{z | G z},c,‖y‖+1,b.mono (fun _ j _ s ↦ le_of_lt (k j s))⟩

public lemma point_limit (L : Ultrafilter ι) (j : x ∈ regularSet (L:Filter ι) Y) :
    ∃ y, Tendsto (fun i ↦ Y i x) (L:Filter ι) (𝓝 y) := by
  obtain ⟨S,h,B,k⟩ := j
  have a : closedBall (0:ℂ) B ∈ L.map (fun i ↦ Y i x) :=
    Ultrafilter.mem_map.mpr (k.mono fun _ e ↦ mem_closedBall_zero_iff.mpr (e _ (mem_of_mem_nhds h)))
  obtain ⟨y,_,t⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ a
  rw [Ultrafilter.coe_map] at t
  exact ⟨y,t⟩

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
