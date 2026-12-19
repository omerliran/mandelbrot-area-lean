module

public import MandelbrotArea.RimReturnPlaneFlightCount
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
# Extension of local boundedness across a totally disconnected frontier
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
/-- A nonempty open set with totally disconnected frontier fills the complement
of that frontier. -/
public lemma fills_outside (o : IsOpen U) (m : U.Nonempty)
    (t : IsTotallyDisconnected (frontier U)) : (frontier U)ᶜ ⊆ U := by
  obtain ⟨x,a⟩ := m
  have g := exterior_connected isClosed_frontier t
  rw [o.frontier_eq] at g ⊢
  exact g.subset_left_of_subset_union o isClosed_closure.isOpen_compl
    (disjoint_compl_right_iff_subset.mpr subset_closure)
    (fun _ v ↦ or_iff_not_imp_left.mpr (fun b c ↦ v ⟨c,b⟩))
    ⟨x,fun u ↦ u.2 a,a⟩

/-- The maximum principle on compact neighborhoods of arbitrary shape. -/
public lemma fill_compact (a : ∀ᶠ i in l, AnalyticOnNhd ℂ (Y i) S)
    (k : IsCompact S) (m : x ∈ interior S)
    (g : frontier S ⊆ regularSet l Y) : x ∈ regularSet l Y := by
  obtain ⟨B,b⟩ := BoundedOn.compact
    (k.of_isClosed_subset isClosed_frontier k.isClosed.frontier_subset) g
  refine ⟨S,mem_interior_iff_mem_nhds.mp m,B,?_⟩
  filter_upwards [a,b] with i h w z n
  exact Complex.norm_le_of_forall_mem_frontier_norm_le k.isBounded
    (h.mono k.isClosed.closure_subset).differentiableOn.diffContOnCl w (subset_closure n)

public theorem regular_extension (a : Holomorphic l Y D)
    (m : (regularSet l Y).Nonempty) (t : IsTotallyDisconnected (frontier (regularSet l Y))) :
    D ⊆ regularSet l Y := by
  intro x i
  obtain ⟨r,p,u⟩ := a x i
  obtain ⟨K,k,v,b,_,w⟩ := surround isClosed_frontier t x p
  exact fill_compact (u.mono fun _ h ↦ h.mono b) k v
    ((show frontier K ⊆ (frontier (regularSet l Y))ᶜ from
      fun _ f ↦ disjoint_left.mp w f).trans (fills_outside regularSet_open m t))

/-- Any frontier point in the analytic domain is blocked. Outside the limiting orbit
there can be at most countably many such points. -/
public theorem thin_frontier (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (T : Tested c κ₀ (L:Filter ι) Z₀ B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (t : IsTotallyDisconnected (postLimit (L:Filter ι) c κ₀))
    (a : Holomorphic (L:Filter ι) (forms c κ₀ Z₀) (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)))
    (p : 1 ≤ M) (h : ∀ᶠ i in (L:Filter ι), ∀ z ∈ patch c (κ₀ i) (2*M),
      ‖forms c κ₀ Z₀ i z‖ ≤ 1) :
    IsTotallyDisconnected (frontier (regularSet (L:Filter ι) (forms c κ₀ Z₀))) := by
  apply add_countable post_closed t
  have N := Punctured.Branch.all_posts L s b T.shield
  have C := blocked_countable L s q t (fun i ↦ reference c (κ₀ i) M)
  apply (N.union C).mono
  rw [regularSet_open.frontier_eq]
  rintro z ⟨⟨j,u⟩,v⟩
  by_cases f : z ∈ domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)
  · exact Or.inr ⟨blocked L s T q a f j u p h,v⟩
  exact Or.inl f

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
