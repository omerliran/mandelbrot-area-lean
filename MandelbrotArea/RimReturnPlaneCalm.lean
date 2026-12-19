module

public import MandelbrotArea.RimReturnPlaneSparse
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
# Propagating local boundedness through isolated exceptional points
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
public lemma open_calm (f : ℂ → ℂ) : IsOpen (calm f) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨r,B,p,w⟩
  apply mem_of_superset (ball_mem_nhds x p)
  intro y m
  obtain ⟨t,q,k⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds m)
  exact ⟨t,B,q,fun n z l ↦ w n z (k l)⟩

namespace Sparse
variable (Ξ : Sparse f E b)
include Ξ

public lemma closed : IsClosed (calm f) := by
  apply isClosed_of_closure_subset
  intro x m
  by_contra h
  obtain ⟨r,p,t⟩ := Ξ.isolated x
  obtain ⟨y,u,k⟩ := Metric.mem_closure_iff.mp m r p
  have l : 0 < dist x y := dist_pos.mpr (fun e ↦ h (e.symm ▸ u))
  obtain ⟨δ,M,d,j⟩ := u
  exact h (Ξ.circle l (fun z e ↦ t z (by linarith only [e,k]))
    (fun n ↦ ⟨y,mem_sphere.mpr (dist_comm _ _),j n y (mem_ball_self d)⟩))

public lemma fixed_calm (u : f 0 ≠ 0) (h : f x = x) : x ∈ calm f := by
  have x₀ : x ≠ 0 := fun e ↦ u (e ▸ h)
  have p₀ := norm_pos_iff.mpr x₀
  obtain ⟨r,p,t⟩ := Ξ.isolated x
  refine Ξ.circle (B:=2*‖x‖) p t fun n ↦ ?_
  have w : f^[n] x = x := IsFixedPt.iterate h n
  have l (z) (m : z ∈ closedBall x r) : f^[n] z ≠ 0 := by
    by_cases e : z = x
    · rwa [e,w]
    have k := t z (by linarith only [mem_closedBall.mp m,p]) e
    exact fun i ↦ Ξ.avoid k n (i.symm ▸ Ξ.first)
  by_contra! a
  have q : AnalyticOnNhd ℂ (fun z ↦ (f^[n] z)⁻¹) (closedBall x r) :=
    fun z m ↦ (iterates Ξ.regular n z (mem_univ _)).inv (l z m)
  have o := maximum (B:=(2*‖x‖)⁻¹) p q (fun z m ↦ by
    rw [norm_inv]
    exact (inv_anti₀ (by positivity) (a z m).le))
    (mem_ball_self p)
  rw [w,norm_inv] at o
  exact (inv_lt_inv₀ (by positivity) p₀).mpr (by linarith only [p₀]) |>.not_ge o

public theorem compact (u : f 0 ≠ 0) (e : ∀ z, f (-z) = f z) (k : IsCompact S) :
    ∃ B : ℝ, ∀ n : ℕ, ∀ z ∈ S, ‖f^[n] z‖ ≤ B := by
  obtain ⟨x,h⟩ := fixed Ξ.regular e
  have d : calm f = univ := IsClopen.eq_univ ⟨Ξ.closed,open_calm _⟩ ⟨x,Ξ.fixed_calm u h⟩
  refine k.induction_on (p:=fun U ↦ ∃ B : ℝ, ∀ n : ℕ, ∀ z ∈ U, ‖f^[n] z‖ ≤ B) ?_ ?_ ?_ ?_
  · exact ⟨0,fun _ _ h ↦ (notMem_empty _ h).elim⟩
  · rintro A B t ⟨M,W⟩
    exact ⟨M,fun n z a ↦ W n z (t a)⟩
  · rintro A B ⟨M,W⟩ ⟨N,L⟩
    refine ⟨max M N,fun n z q ↦ ?_⟩
    rcases q with q|q
    · exact (W n z q).trans (le_max_left _ _)
    exact (L n z q).trans (le_max_right _ _)
  intro z _
  obtain ⟨r,M,p,b⟩ := (show z ∈ calm f by rw [d]; trivial)
  exact ⟨ball z r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ p),M,b⟩

end Sparse

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
