module

public import MandelbrotArea.RimReturnPlaneContinuationOpposite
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
# Agreement of lifts and continuation of identity limits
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

public lemma agree (p : 0 < r) (a : r ≤ d) (b : r ≤ R) (h : Lift c g w n d)
    (k : Lift c f w n R) (j : g w = f w) : EqOn g f (ball w r) := by
  have D := ball_subset_ball (x:=w) a
  have E := ball_subset_ball (x:=w) b
  have m := mem_ball_self (x:=w) p
  apply (h.ana.mono D).eqOn_of_preconnected_of_eventuallyEq (k.ana.mono E)
    (convex_ball _ _).isPreconnected m
  have t := norm_pos_iff.mpr (k.inj.deriv_ne_zero isOpen_ball (E m) (k.ana _ (E m)))
  have y : f '' ball w R ∈ 𝓝 (g w) := by
    rw [j]
    exact mem_of_superset (ball_mem_nhds _ (show 0 < R*‖deriv f w‖/4 by
      have := k.radius;positivity)) (koebe_quarter' k.ana k.inj)
  filter_upwards [ball_mem_nhds w p,(h.ana w (D m)).continuousAt.eventually y] with x i q
  obtain ⟨z,l,v⟩ := q
  have u := congrArg ((quad c)^[n]) v
  rw [k.inv _ l,h.inv _ (D i)] at u
  exact v.symm.trans (congrArg f u)

public lemma select {α : Type} [Nonempty α] {p : ι → α → Prop}
    (h : ∀ᶠ i in l, ∃ y, p i y) : ∃ f : ι → α, ∀ᶠ i in l, p i (f i) := by
  have q (i : ι) : ∃ y, (∃ y, p i y) → p i y := by
    by_cases e : ∃ y, p i y
    · exact ⟨_,fun _ ↦ e.choose_spec⟩
    exact ⟨Classical.ofNonempty,fun a ↦ (e a).elim⟩
  obtain ⟨f,g⟩ := Classical.skolem.mp q
  exact ⟨f,h.mono g⟩

public lemma spread_limit (L : Ultrafilter ι) (p : 0 < r) (h : 0 < d)
    (b : BoundedOn (L:Filter ι) Y (ball x d))
    (a : ∀ᶠ i in (L:Filter ι), AnalyticOnNhd ℂ (Y i) (ball x d))
    (m : ∀ z ∈ ball x r, Tendsto (fun i ↦ Y i z) (L:Filter ι) (𝓝 z)) :
    ∀ z ∈ ball x d, Tendsto (fun i ↦ Y i z) (L:Filter ι) (𝓝 z) := by
  have j : Holomorphic (L:Filter ι) Y (ball x d) := by
    intro z u
    obtain ⟨ε,t,v⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds u)
    exact ⟨ε,t,a.mono fun i g ↦ g.mono v⟩
  obtain ⟨H,f,g⟩ := regular_limit L j isOpen_ball (b.inside isOpen_ball)
  have T (z : ℂ) (v : z ∈ ball x d) :
      Tendsto (fun i ↦ Y i z) (L:Filter ι) (𝓝 (H z)) :=
    (g z v).comp tendsto_id tendsto_const_nhds
  have J : EqOn H (fun z ↦ z) (ball x d) := by
    apply f.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
      (convex_ball _ _).isPreconnected (mem_ball_self h)
    filter_upwards [ball_mem_nhds x p,ball_mem_nhds x h] with z u v
    exact tendsto_nhds_unique (T z v) (m z u)
  intro z v
  have e := T _ v
  rwa [J v] at e

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
