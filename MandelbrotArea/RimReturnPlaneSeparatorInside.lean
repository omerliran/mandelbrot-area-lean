module

public import MandelbrotArea.RimReturnPlaneSeparatorCompact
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
# A path separated from the frontier stays in a compact part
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}


open Rescaling.Growth

/-- Points a prescribed distance from the frontier, in the closure
of the component and inside a bounded observation disk. -/
@[expose] public def inside (U : Set ℂ) (T d : ℝ) :=
  closedBall (0:ℂ) (T+d) ∩ closure U ∩ {x | ∀ w ∈ frontier U, d ≤ dist x w}

public lemma inside_compact (U : Set ℂ) (T d : ℝ) : IsCompact (inside U T d) := by
  apply ((isCompact_closedBall _ _).inter_right isClosed_closure).inter_right
  simp only [ofPred_forall]
  exact isClosed_iInter (fun w ↦ isClosed_iInter (fun _ ↦
    isClosed_le continuous_const (continuous_id.dist continuous_const)))

public lemma inside_sub (o : IsOpen U) (p : 0 < d) : inside U T d ⊆ U := by
  intro x j
  by_contra n
  have b : x ∈ frontier U := by rw [o.frontier_eq]; exact ⟨j.1.2,n⟩
  exact p.not_ge (by simpa using j.2 x b)

public lemma step (o : IsOpen U) (p : 0 < d)
    (m : x ∈ U) (s : ∀ w ∈ frontier U, 3*d ≤ dist x w)
    (a : dist x y ≤ d) : y ∈ U := by
  by_contra n
  obtain ⟨w,g,h,q⟩ := Plane.touch o (convex_closedBall x d).isPreconnected
    ⟨x,mem_closedBall_self p.le,m⟩ (mem_closedBall.mpr ((dist_comm ..).trans_le a)) n
  have b : w ∈ frontier U := by rw [o.frontier_eq]; exact ⟨h,q⟩
  linarith only [s _ b,mem_closedBall.mp g,dist_comm x w,p]

public lemma crossing_inside (o : IsOpen U) (m : (0:ℂ) ∈ U) (p : 0 < d)
    (h : ∀ z ∈ S, ‖z‖ ≤ T ∧ ∀ w ∈ frontier U, 3*d ≤ dist z w)
    (g : Rescaling.Growth.Crossing S d 0 x) (n : x ≠ 0) :
    ball x d ⊆ inside U T d := by
  have A := g (fun z ↦ z ∈ U) m fun _ i _ _ e a ↦ step o p a (h _ i).2 e
  obtain ⟨l,j⟩ := h _ (g.end_mem n)
  intro y e
  have D := mem_ball.mp e
  have a := step o p A j ((dist_comm x y).trans_le D.le)
  refine ⟨⟨mem_closedBall.mpr ?_,subset_closure a⟩,?_⟩
  · rw [← dist_zero_right] at l
    linarith only [dist_triangle y x 0,l,D]
  intro w q
  linarith only [dist_triangle x y w,j w q,D,dist_comm x y,p]

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
