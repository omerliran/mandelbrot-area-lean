module

public import MandelbrotArea.RimReturnPlaneCalm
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
# Backward invariance of zeros for an entire limit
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
/-- No even entire map with the marked critical portrait carries a
nontrivial entire differential with backward invariant zero set. -/
public theorem backward (g : AnalyticOnNhd ℂ f univ) (v : ∀ z, f (-z) = f z)
    (d : deriv f 0 = 0) (u : f 0 ≠ 0) (e : f b = 0)
    (h : AnalyticOnNhd ℂ H univ) (o : H 0 = 0)
    (p : ∀ z, H (f z) = 0 → H z = 0) : H = 0 := by
  by_contra n
  have m : b ≠ 0 := fun w ↦ u (w ▸ e)
  have l : Sparse f {z | H z = 0} b := by
    refine ⟨g,m,o,p b (by rw [e,o]),p,?_⟩
    intro x
    rcases (h _ (mem_univ x)).eventually_eq_zero_or_eventually_ne_zero with j|j
    · exact (n (funext fun z ↦ h.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ x) j (mem_univ z))).elim
    obtain ⟨r,t,w⟩ := Metric.mem_nhdsWithin_iff.mp j
    exact ⟨r/2,half_pos t,fun y a y₀ ↦ w ⟨mem_ball.mpr (by linarith only [a]),y₀⟩⟩
  obtain ⟨R,j⟩ := unbounded g d u e
  obtain ⟨M,r⟩ := l.compact u v (isCompact_closedBall (0:ℂ) R)
  obtain ⟨i,z,k,J⟩ := j M
  exact J.not_ge (r i _ (ball_subset_closedBall k))

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
