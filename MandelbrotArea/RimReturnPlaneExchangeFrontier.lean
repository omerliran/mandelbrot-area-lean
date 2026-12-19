module

public import MandelbrotArea.RimReturnPlaneExchangeBuffer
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A radial interval of failures of local boundedness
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
@[expose] public def Holomorphic (l : Filter ι) (Y : ι → ℂ → ℂ) (D : Set ℂ) :=
  ∀ x ∈ D, ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l, AnalyticOnNhd ℂ (Y i) (closedBall x r)

public lemma fill (a : ∀ᶠ i in l, AnalyticOnNhd ℂ (Y i) (closedBall x r))
    (p : 0 < r) (s : sphere x r ⊆ regularSet l Y) : x ∈ regularSet l Y := by
  obtain ⟨B,u⟩ := BoundedOn.compact (isCompact_sphere x r) s
  refine ⟨ball x r,ball_mem_nhds _ p,B,?_⟩
  filter_upwards [a,u] with i h t z m
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (h.mono closure_ball_subset_closedBall).differentiableOn.diffContOnCl _ (subset_closure m)
  rwa [frontier_ball x p.ne']

public theorem interval (a : Holomorphic l Y D)
    (d : IsOpen D) (g : IsPreconnected D) (q : (D ∩ regularSet l Y).Nonempty)
    (j : ¬D ⊆ regularSet l Y) :
    ∃ x ∈ D, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ D ∧
      ∀ t : ℝ, 0 < t → t < r → ∃ z ∈ sphere x t, z ∈ closure (regularSet l Y) ∧
        z ∉ regularSet l Y := by
  obtain ⟨w,m,h⟩ := q
  obtain ⟨b,k,v⟩ := not_subset.mp j
  have L := mem_connectedComponentIn h
  obtain ⟨x,u,e,f⟩ := touch (regularSet_open (l:=l) (Y:=Y)).connectedComponentIn
    g ⟨w,m,L⟩ k (fun a ↦ v (connectedComponentIn_subset _ _ a))
  have P : x ∉ regularSet l Y := fun p ↦ f (rejoin h e p)
  obtain ⟨δ,i,o⟩ := Metric.isOpen_iff.mp d x u
  obtain ⟨R,p,M⟩ := a x u
  have z : 0 < dist w x := dist_pos.mpr (fun y ↦ P (y ▸ h))
  refine ⟨x,u,min (δ/2) (min R (dist w x)),lt_min (half_pos i) (lt_min p z),
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self i))).trans o,?_⟩
  intro t r Q
  obtain ⟨y,a₀,o₀⟩ := radius_hit isPreconnected_connectedComponentIn e L r
    (lt_min_iff.mp (lt_min_iff.mp Q).2).2
  have w₁ : ¬sphere x t ⊆ regularSet l Y := by
    apply mt (fill _ r) P
    exact M.mono fun i h ↦ h.mono (closedBall_subset_closedBall
      (lt_min_iff.mp (lt_min_iff.mp Q).2).1.le)
  obtain ⟨b,b₁,b₂⟩ := not_subset.mp w₁
  exact touch regularSet_open (isPreconnected_sphere (by simp) x t)
    ⟨y,o₀,connectedComponentIn_subset _ _ a₀⟩ b₁ b₂

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
