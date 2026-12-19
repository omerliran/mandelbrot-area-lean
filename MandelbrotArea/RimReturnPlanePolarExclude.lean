module

public import MandelbrotArea.RimReturnPlanePolarIsolated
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
# Eliminating the geometric obstruction for fields with controlled poles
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
namespace Polar
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

open Duo

public theorem compact_control (s : InfiniteReturns c) (b : 1 ≤ B)
    (a : ∀ᶠ i in l, Shielded c (κ₀ i) B)
    (k : IsCompact U)
    (v : ∀ x ∈ U, x ∉ Reach.clear l c κ₀ → Isolated (Reach.clear l c κ₀) x) :
    ∃ K ⊆ Reach.clear l c κ₀, IsCompact K ∧
      ∀ {S W}, Protected l c κ₀ S W → K ⊆ S → U ⊆ loose (frontier W) := by
  let P := fun E : Set ℂ ↦ ∃ K ⊆ Reach.clear l c κ₀, IsCompact K ∧
    ∀ {S W}, Protected l c κ₀ S W → K ⊆ S → E ⊆ loose (frontier W)
  apply k.induction_on (p:=P)
  · exact ⟨∅,empty_subset _,isCompact_empty,fun _ _ ↦ empty_subset _⟩
  · rintro E F g ⟨K,j,k,p⟩
    exact ⟨K,j,k,fun h e ↦ g.trans (p h e)⟩
  · rintro E F ⟨K,j,k,p⟩ ⟨J,a,b,q⟩
    refine ⟨K ∪ J,union_subset j a,k.union b,?_⟩
    intro S W h e
    exact union_subset (p h (union_subset_iff.mp e).1) (q h (union_subset_iff.mp e).2)
  intro x m
  by_cases d : x ∈ Reach.clear l c κ₀
  · obtain ⟨r,y,f⟩ := Metric.isOpen_iff.mp domain_open _ d
    refine ⟨ball x (r/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos y)),
      closedBall x (r/2),(closedBall_subset_ball (half_lt_self y)).trans f,
      isCompact_closedBall _ _,?_⟩
    intro S W h j
    apply thin_ball h.toWall
    exact fun z _ l ↦ h.inside (j (mem_closedBall.mpr l))
  obtain ⟨r,p,H,V⟩ := isolate s b a (v x m d)
  exact ⟨ball x r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ p),
    sphere x r,H,isCompact_sphere _ _,fun w i ↦ V w i⟩

public theorem no_protected (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ᶠ i in l, Shielded c (κ₀ i) B)
    (g : Accumulation (postLimit l c κ₀) (Reach.clear l c κ₀)) :
    ∃ S ⊆ Reach.clear l c κ₀, IsCompact S ∧ ¬∃ W, Protected l c κ₀ S W := by
  let V := loose (uncovered ∅ (postLimit l c κ₀) (Reach.clear l c κ₀))
  obtain ⟨R,r⟩ := g.far
  have k : IsCompact Vᶜ := (isCompact_closedBall (0:ℂ) R).of_isClosed_subset
    loose_open.isClosed_compl (compl_subset_comm.mp r)
  obtain ⟨S,j,v,m⟩ := compact_control s b h k
    (fun x a n ↦ Classical.byContradiction fun z ↦ a (g.test x n z))
  refine ⟨S,j,v,?_⟩
  rintro ⟨W,w⟩
  have u : ∀ x, x ∈ loose (frontier W) := by
    intro x
    by_cases i : x ∈ V
    · obtain ⟨O,o,p,t⟩ := i
      refine ⟨O,o,p,?_⟩
      exact fun I b e ↦ t I (fun _ a ↦ ⟨⟨notMem_empty _,(w.blocked (b a).1).2⟩,(b a).2⟩) e
    exact m w Subset.rfl i
  exact w.toWall.not_thin (fun I a b ↦
    loose_separated isClosed_frontier I (fun x i ↦ ⟨a i,u x⟩) b)

end Polar

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
