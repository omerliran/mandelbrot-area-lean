module

public import MandelbrotArea.RimReturnPlaneFlightRegions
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
# Local tests of total disconnectedness at the excluded points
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

/-- The part of the plane admitting a neighborhood on which Z is totally
disconnected. A point outside the closure of Z is included automatically. -/
@[expose] public def loose (Z : Set ℂ) : Set ℂ :=
  {x | ∃ V, IsOpen V ∧ x ∈ V ∧ IsTotallyDisconnected (Z ∩ V)}

public lemma loose_open : IsOpen (loose U) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨V,v,i,t⟩
  exact mem_of_superset (v.mem_nhds i) (fun y m ↦ ⟨V,v,m,t⟩)

public theorem loose_separated (h : IsClosed U) :
    IsTotallyDisconnected (U ∩ loose U) := by
  intro I j k x m y n
  by_contra f
  obtain ⟨V,o,a,t⟩ := (j m).2
  obtain ⟨r,p,s⟩ := Metric.isOpen_iff.mp o x a
  let d := min r (dist x y)
  have b := lt_min p (dist_pos.mpr f)
  have e : closedBall x (d/2) ⊆ V :=
    (closedBall_subset_ball ((half_lt_self b).trans_le (min_le_left _ _))).trans s
  have g : IsTotallyDisconnected (U ∩ closedBall x (d/2)) :=
    fun A z q ↦ t A (z.trans (inter_subset_inter_right _ e)) q
  obtain ⟨K,l,v,i,_,w⟩ := surround (h.inter isClosed_closedBall) g x (half_pos b)
  have B : I ⊆ interior K ∪ Kᶜ := by
    intro z u
    by_cases q : z ∈ K
    · left
      by_contra F
      exact disjoint_left.mp w ⟨subset_closure q,F⟩ ⟨(j u).1,i q⟩
    exact Or.inr q
  have F := k.subset_left_of_subset_union isOpen_interior l.isClosed.isOpen_compl
    (disjoint_left.mpr fun _ L M ↦ M (interior_subset L)) B ⟨x,m,v⟩
  have L := mem_closedBall.mp (i (interior_subset (F n)))
  rw [dist_comm] at L
  exact ((half_lt_self b).trans_le (min_le_right _ _)).not_ge L

public lemma uncovered_closed : IsClosed (uncovered ∅ U D) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x m
  have b : ∃ O, Region O ∧ O ⊆ D ∧ O ⊆ Uᶜ ∧ x ∈ O := by
    by_contra v
    exact m ⟨notMem_empty _,v⟩
  obtain ⟨O,r,d,e,i⟩ := b
  exact mem_of_superset (r.opened.mem_nhds i) (fun y k n ↦ n.2 ⟨O,r,d,e,k⟩)

/-- Only the neighborhoods of forbidden prefix positions and the tail at
infinity matter. There is no condition elsewhere on compact subsets of D. -/
public structure Ends (U D : Set ℂ) : Prop where
  local_test : Dᶜ ⊆ loose (uncovered ∅ U D)
  far : ∃ R : ℝ, (closedBall 0 R)ᶜ ⊆ loose (uncovered ∅ U D)

public theorem Ends.trim (h : Ends U D) :
    ∃ S : Set ℂ, IsCompact S ∧ S ⊆ D ∧ IsTotallyDisconnected (uncovered S U D) := by
  let V := loose (uncovered ∅ U D)
  obtain ⟨R,r⟩ := h.far
  have k : IsCompact Vᶜ := (isCompact_closedBall (0:ℂ) R).of_isClosed_subset
    loose_open.isClosed_compl (compl_subset_comm.mp r)
  refine ⟨Vᶜ,k,compl_subset_comm.mp h.local_test,?_⟩
  intro I i j
  apply loose_separated (U:=uncovered ∅ U D) uncovered_closed I _ j
  intro x m
  exact ⟨⟨notMem_empty _,(i m).2⟩,not_not.mp (i m).1⟩

public theorem ends_coverage (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < R)
    (g : Ends (postLimit (L:Filter ι) c κ₀)
      (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)))
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι), Trial c B T R N ε (κ₀ i)) : Ample c := by
  obtain ⟨S,k,m,v⟩ := g.trim
  exact regions_coverage L s b t p k m v w

public theorem interior_ends {u : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < R)
    (g : Ends (postLimit (L:Filter ι) c κ₀)
      (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)))
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u ε (κ₀ i)) : Ample c := by
  obtain ⟨d,J,y,F⟩ := InteriorTrial.reduce u s b t e p
  exact ends_coverage (N:=J) L s b t y g fun ε z ↦ (w _ z).mono (fun _ ↦ F)


end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
