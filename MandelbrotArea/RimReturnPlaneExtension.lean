module

public import MandelbrotArea.RimReturnPlaneTransport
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
import Mathlib.Analysis.Complex.Polynomial.Basic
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
# Testing an entire continuation of a single forward chart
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
/-- No compact backward invariant subset or bound on the growth of
the differential is needed when the forward chart extends. -/
public theorem extension (S₀ : Span G v D univ) (d : v ≠ 0)
    (z₀ : (0:ℂ) ∈ D) (b₀ : G 0 ≠ 0)
    (m : Matches f G v D) (g : AnalyticOnNhd ℂ f univ)
    (h : AnalyticOnNhd ℂ H univ)
    (o : IsOpen V₀) (j : V₀.Nonempty) (s : V₀ ⊆ D) (r : Direct G H v V₀) :
    H = 0 := by
  by_contra n
  obtain ⟨A,t,F⟩ := transport S₀ d m (subset_univ _) isPreconnected_univ g h n o j s r
  obtain ⟨p,q,e⟩ := S₀.critical
  have P : (0:ℂ)^2 = G p := by simp [e]
  have k : 0 ∈ region G D := ⟨p,q,P.symm⟩
  have a := match_slope S₀ d m q P (g 0 (mem_univ _))
  rw [mul_zero,zero_mul] at a
  have f₀ := (mul_eq_zero.mp a).resolve_left (S₀.deriv_ne q)
  have y : f 0 ≠ 0 := by
    rw [m _ q _ P]
    exact mul_ne_zero d (fun w ↦ b₀ (w ▸ e))
  have l : ∀ z, f (-z) = f z := by
    have b : AnalyticOnNhd ℂ (fun z ↦ f (-z)) univ :=
      fun z _ ↦ (g _ (mem_univ _)).comp (analyticAt_id.neg (x:=z))
    suffices EqOn (fun z ↦ f (-z)) f univ from fun z ↦ this (mem_univ z)
    apply b.eqOn_of_preconnected_of_eventuallyEq g isPreconnected_univ (mem_univ 0)
    filter_upwards [(S₀.opened Subset.rfl S₀.source).mem_nhds k] with z w
    obtain ⟨u,i,L⟩ := w
    change G u = z^2 at L
    exact (m u i _ ((neg_sq z).trans L.symm)).trans (m u i z L.symm).symm
  obtain ⟨b,u⟩ := IsAlgClosed.exists_pow_nat_eq (G 0) (by decide : 0 < (2:ℕ))
  have e₀ := (S₀.zeros d isPreconnected_univ h o j s r).1
  refine n (backward g l f₀ y ((m 0 z₀ b u).trans (mul_zero _)) h e₀ ?_)
  intro z w
  have a := F z (mem_univ _)
  rw [w,mul_zero] at a
  exact (mul_eq_zero.mp a.symm).resolve_left t

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
