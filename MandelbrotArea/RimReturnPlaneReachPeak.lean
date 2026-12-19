module

public import MandelbrotArea.RimReturnPlaneReachLag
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
# The outermost omitted point near a puncture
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
namespace Reach

/-- The outermost missing point inside a bounded collar is a frontier point. -/
public theorem outermost (o : IsOpen W) (g : sphere x r ⊆ W)
    (p : 0 < dist z x) (m : dist z x ≤ r) (q : z ∉ W) :
    ∃ y ∈ frontier W, 0 < dist y x ∧ dist y x < r ∧
      ∀ w : ℂ, w ∉ W → dist w x ≤ r → dist w x ≤ dist y x := by
  have k := (isCompact_closedBall x r).inter_right o.isClosed_compl
  obtain ⟨y,⟨i,j⟩,h⟩ := k.exists_isMaxOn ⟨z,mem_closedBall.mpr m,q⟩
    (f:=fun w ↦ dist w x) (continuous_id.dist continuous_const).continuousOn
  have u : 0 < dist y x := p.trans_le (h ⟨mem_closedBall.mpr m,q⟩)
  have t := lt_of_le_of_ne (mem_closedBall.mp i) (fun e ↦ j (g (mem_sphere.mpr e)))
  refine ⟨y,?_,u,t,fun _ w e ↦ h ⟨mem_closedBall.mpr e,w⟩⟩
  rw [o.frontier_eq]
  refine ⟨?_,j⟩
  by_contra a
  have b : y ∈ frontier (closedBall x (dist y x)) := by
    rw [frontier_closedBall x u.ne']
    exact mem_sphere.mpr rfl
  apply b.2
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (inter_mem (isOpen_ball.mem_nhds (mem_ball.mpr t))
    (isClosed_closure.isOpen_compl.mem_nhds (show y ∈ (closure W)ᶜ from a))) ?_
  exact fun w l ↦ mem_closedBall.mpr (h ⟨ball_subset_closedBall l.1,
    fun m ↦ l.2 (subset_closure m)⟩)

/-- Sufficient transfer from a neighborhood of a single puncture. -/
@[expose] public def collar (z : ℂ) (r t : ℝ) :=
  closedBall z r \ ball z t

public lemma collar_compact (z : ℂ) (r t : ℝ) : IsCompact (collar z r t) :=
  (isCompact_closedBall z r).diff isOpen_ball

public lemma collar_mem (a : t ≤ dist z x) (b : dist z x ≤ r) : z ∈ collar x r t :=
  ⟨mem_closedBall.mpr b,fun v ↦ a.not_gt (mem_ball.mp v)⟩

public lemma filled_if (o : IsOpen W) (i : collar x R r ⊆ W) (b : r ≤ R)
    (h : ∀ z ∈ frontier W, 0 < dist z x → dist z x < r →
      ∃ y, y ∉ W ∧ dist z x < dist y x ∧ dist y x ≤ R) :
    ∀ z : ℂ, 0 < dist z x → dist z x ≤ R → z ∈ W := by
  intro z p m
  by_contra q
  obtain ⟨y,e,u,t,v⟩ := outermost o
    (fun _ l ↦ i (collar_mem (b.trans (mem_sphere.mp l).ge) (mem_sphere.mp l).le)) p m q
  have j : dist y x < r := lt_of_not_ge (fun a ↦
    (show y ∉ W by rw [o.frontier_eq] at e;exact e.2) (i (collar_mem a t.le)))
  obtain ⟨w,a₀,q₀,b₀⟩ := h y e u j
  exact q₀.not_ge (v w a₀ b₀)

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
