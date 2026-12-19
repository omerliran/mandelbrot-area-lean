module

public import MandelbrotArea.RimReturnPlaneFlightPassage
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
# Separate open regions exclude every regularity frontier point they contain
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

/-- Each point may use its own connected region around the origin.
The compact set S is allowed to intersect the full limiting orbit. -/
@[expose] public def uncovered (S U D : Set ℂ) : Set ℂ :=
  {x | x ∉ S ∧ ¬ ∃ O, Region O ∧ O ⊆ D ∧ O ⊆ Uᶜ ∧ x ∈ O}

public lemma compact_window (h : IsCompact S) (j : S ⊆ domain l c κ₀ ν₀) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ i in l, S ⊆ Punctured.window c (κ₀ i) (ν₀ i) M := by
  let P := fun K : Set ℂ ↦ ∃ M : ℝ, 1 ≤ M ∧
    ∀ᶠ i in l, K ⊆ Punctured.window c (κ₀ i) (ν₀ i) M
  apply h.induction_on (p:=P)
  · exact ⟨1,le_rfl,Eventually.of_forall (fun _ ↦ empty_subset _)⟩
  · rintro K T q ⟨M,m,t⟩
    exact ⟨M,m,t.mono fun _ v ↦ q.trans v⟩
  · rintro K T ⟨M,m,t⟩ ⟨N,n,u⟩
    refine ⟨max M N,m.trans (le_max_left _ _),?_⟩
    filter_upwards [t,u] with i x y
    exact union_subset (x.trans (larger (one_pos.trans_le m) (le_max_left _ _)))
      (y.trans (larger (one_pos.trans_le n) (le_max_right _ _)))
  intro x i
  obtain ⟨M,d,m,p,u⟩ := eventually_inside (j i)
  exact ⟨ball x d,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ p),M,m,u⟩

public theorem frontier_uncovered (L : Ultrafilter ι) (s : InfiniteReturns c)
    (T : Tested c κ₀ (L:Filter ι) Z₀ B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (j : postLimit (L:Filter ι) c κ₀ ⊆ U)
    (e : D ⊆ domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1))
    (a : Holomorphic (L:Filter ι) (forms c κ₀ Z₀) (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)))
    (p : 1 ≤ M) (h : ∀ᶠ i in (L:Filter ι), ∀ z ∈ patch c (κ₀ i) (2*M),
      ‖forms c κ₀ Z₀ i z‖ ≤ 1)
    (f : S ⊆ regularSet (L:Filter ι) (forms c κ₀ Z₀)) :
    frontier (regularSet (L:Filter ι) (forms c κ₀ Z₀)) ⊆ uncovered S U D := by
  rw [regularSet_open.frontier_eq]
  rintro x ⟨b,g⟩
  refine ⟨fun u ↦ g (f u),?_⟩
  rintro ⟨O,r,k,d,m⟩
  have E := mem_closure_iff_nhds.mp b O (r.opened.mem_nhds m)
  exact g (r.propagate L s T q (d.trans (compl_subset_compl.mpr j)) (k.trans e) a p h E m)

/-- It suffices to control one compact set of ordinary points at the normalization
stage. No common component of the complement of the obstacle is required. -/
@[expose] public def Tracks (c : ℂ) (U D S : Set ℂ) (M ε : ℝ) (k : ℕ) :=
  Near c U ε k ∧ InitialNear c D ε k ∧ S ⊆ patch c k M

public lemma Tracks.relax (h : Tracks c U D S M ε k) (v : ε ≤ δ) :
    Tracks c U D S M δ k :=
  ⟨h.1.relax v,h.2.1.relax v,h.2.2⟩


end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
