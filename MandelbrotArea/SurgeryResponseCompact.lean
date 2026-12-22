module

public import MandelbrotArea.SurgeryResponseZero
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
# A local convergence lemma for bounded holomorphic nets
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
/-- Bounded holomorphic functions converging pointwise converge locally
uniformly. This version works for an arbitrary nontrivial filter. -/
public theorem local_limit {L : Filter ι} [NeBot L] (o : IsOpen U)
    (d : ∀ i, DifferentiableOn ℂ (Z i) U) (h : ∀ i z, z ∈ U → ‖Z i z‖ ≤ B)
    (v : ∀ z ∈ U, Tendsto (fun i ↦ Z i z) L (𝓝 (f z))) :
    TendstoLocallyUniformlyOn Z f L U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε p c b
  obtain ⟨r,y,w⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds b)
  have s (z : ℂ) (u : z ∈ ball c r) (i : ι) :
      dist (Z i z) (Z i c) ≤ 2*B/r*dist z c := by
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball ((d i).mono w) ?_ u
    intro a m
    apply mem_closedBall.mpr
    rw [two_mul]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (h i a (w m)) (h i c b))
  have a : ContinuousAt (fun z ↦ 2*B/r*dist z c) c := by fun_prop
  have t := a.eventually (gt_mem_nhds (show 2*B/r*dist c c < ε/3 by simp; positivity))
  let S := {z | 2*B/r*dist z c < ε/3}
  refine ⟨ball c r ∩ S,mem_nhdsWithin_of_mem_nhds
    (inter_mem (ball_mem_nhds _ y) t),?_⟩
  filter_upwards [(v c b).eventually (ball_mem_nhds _ (by positivity : 0 < ε/3))] with i k
  intro z u
  have e := u.1
  have m : 2*B/r*dist z c < ε/3 := u.2
  have g : dist (f z) (f c) ≤ 2*B/r*dist z c :=
    le_of_tendsto ((v z (w e)).dist (v c b)) (Eventually.of_forall (s z e))
  apply lt_of_le_of_lt (dist_triangle4_right (f z) (Z i z) (f c) (Z i c))
  have l := mem_ball.mp k
  linarith only [m,g,l,s z e i,dist_comm (Z i c) (f c)]
end TestResponse
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
