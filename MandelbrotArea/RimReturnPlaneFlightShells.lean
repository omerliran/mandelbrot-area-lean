module

public import MandelbrotArea.RimReturnPlaneFlightRegion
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
# Only the punctures and infinity require arbitrarily close boundaries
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
/-- The geometric data only test the punctures of the original domain and
infinity. There is no requirement near the other limiting orbit points. -/
public structure Shells (O D : Set ℂ) : Prop where
  opened : IsOpen O
  connected : IsConnected O
  inside : O ⊆ D
  inner : ∀ z ∉ D, ∀ r : ℝ, 0 < r → ∃ K : Set ℂ, IsCompact K ∧
    z ∈ interior K ∧ K ⊆ closedBall z r ∧ frontier K ⊆ O
  outer : ∀ R : ℝ, 0 < R → ∃ K : Set ℂ, IsCompact K ∧
    closedBall 0 R ⊆ interior K ∧ IsPreconnected (frontier K) ∧ frontier K ⊆ O

public theorem Shells.region (h : Shells O D) : Region O := by
  obtain ⟨K,k,v,g,m⟩ := h.outer 1 one_pos
  exact ⟨h.opened,h.connected,frontier K,m,
    k.of_isClosed_subset isClosed_frontier k.isClosed.frontier_subset,g,
    surround_hull k (interior_subset (v (mem_closedBall_self zero_le_one)))⟩

/-- A single compact obstacle covers all the punctures of interest while leaving
a prescribed point outside. -/
public lemma Shells.remove (h : Shells O D) (m : x ∈ D) (k : IsCompact S)
    (l : S ⊆ Dᶜ) :
    ∃ K : Set ℂ, IsCompact K ∧ S ⊆ interior K ∧ x ∉ K ∧ frontier K ⊆ O := by
  let P := fun S ↦ ∃ K : Set ℂ, IsCompact K ∧ S ⊆ interior K ∧ x ∉ K ∧ frontier K ⊆ O
  apply k.induction_on (p:=P)
  · exact ⟨∅,isCompact_empty,empty_subset _,by simp,by simp⟩
  · rintro U V i ⟨K,k₀,u,e,f⟩
    exact ⟨K,k₀,i.trans u,e,f⟩
  · rintro U V ⟨A,a,u,e,p⟩ ⟨B,b,v,d,q⟩
    refine ⟨A ∪ B,a.union b,union_subset (u.trans (interior_mono subset_union_left))
      (v.trans (interior_mono subset_union_right)),fun n ↦ n.elim e d,?_⟩
    exact (frontier_union_subset _ _).trans
      (union_subset (inter_subset_left.trans p) (inter_subset_right.trans q))
  intro z j
  have e : 0 < dist x z := dist_pos.mpr fun t ↦ l j (t ▸ m)
  obtain ⟨K,a,u,b,f⟩ := h.inner z (l j) _ (half_pos e)
  exact ⟨interior K,mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds u),
    K,a,Subset.rfl,fun v ↦ (half_lt_self e).not_ge (mem_closedBall.mp (b v)),f⟩

public theorem Shells.encloses (h : Shells O D) (p : IsOpen D) : Encloses O D := by
  intro x m
  obtain ⟨K,k,i,_,f⟩ := h.outer (‖x‖+1) (by positivity)
  have v : x ∈ interior K := i (mem_closedBall_zero_iff.mpr (by linarith))
  obtain ⟨A,a,b,e,u⟩ := h.remove m (k.inter_right p.isClosed_compl) inter_subset_right
  refine ⟨K ∩ (interior A)ᶜ,?_,k.inter_right isOpen_interior.isClosed_compl,?_,?_⟩
  · exact fun z j ↦ by_contra fun g ↦ j.2 (b ⟨j.1,g⟩)
  · rw [mem_interior_iff_mem_nhds]
    exact inter_mem (mem_interior_iff_mem_nhds.mp v) (mem_of_superset
      (a.isClosed.isOpen_compl.mem_nhds e) (compl_subset_compl.mpr interior_subset))
  apply (frontier_inter_subset _ _).trans
  rw [frontier_compl]
  exact union_subset (inter_subset_left.trans f)
    (inter_subset_right.trans (frontier_interior_subset.trans u))

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
