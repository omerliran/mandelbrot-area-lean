module

public import MandelbrotArea.SurgeryDeformQuartic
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
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Analysis.Complex.LocallyUniformLimit

import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Continuity of the divided differences through critical returns
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response


variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding

open Obstruction MandelbrotArea.Univalent
open Renorm.Julia
open ExteriorKernel
open HolomorphicTests
open KernelModulus
namespace TestResponse
variable {f g : ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

variable {P : ℂ → ℕ → ℂ → ℂ} {T : ℂ → ℂ → ℂ} {Y : ℕ → ℂ → ℂ}
  {ι : Type} {Z : ι → ℂ → ℂ}
/-- A single term is uniformly small when evaluated close to zero,
even as the parameter and the holomorphic test vary. -/
public lemma near (s : c ∈ M) (q : x ∈ body c) (h : Family φ B)
    (e : 0 < δ) (r : ‖x‖ ≤ δ) (k : 7 ≤ 2^m*δ) (i n : ℕ) :
    ‖(HolomorphicTests.advance c)^[n+1] (φ i) x‖ ≤ 20480*((m:ℝ)+1)*δ*B := by
  have y := log_bound s q (Julia.origin s) (h.change (fun _ ↦ i)) e (by rwa [dist_zero_right])
    k {n+1}
  simpa only [Finset.sum_singleton,difference,iterate_succ_apply',HolomorphicTests.advance,
    mul_zero,inv_zero,zero_mul,sub_zero] using y

public lemma regular_zero (o : IsOpen U) (l : U ⊆ M) (b : c ∈ U)
    (h : ∀ z ∈ U, Family (P z) B) (v : critical i c = 0) (j n : ℕ) :
    ContinuousAt (fun z ↦ HolomorphicTests.row z (P z j) (n+1) i) c := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨m,δ,d,u,k⟩ := small_radius B p
  have t := (critical_entire i).continuous.continuousAt (x:=c)
  have z : HolomorphicTests.row c (P c j) (n+1) i = 0 := by
    rw [HolomorphicTests.row_succ,v,mul_zero,inv_zero,zero_mul]
  filter_upwards [o.eventually_mem b,t.eventually (ball_mem_nhds _ d)] with y a e
  simp only [z,dist_zero_right]
  have r := mem_ball.mp e
  rw [v,dist_zero_right] at r
  exact (near (l a) (contains (l a) i) (h y a) d r.le u j n).trans_lt k
end TestResponse
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
