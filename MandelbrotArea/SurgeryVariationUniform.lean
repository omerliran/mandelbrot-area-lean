module

public import MandelbrotArea.SurgeryVariationApprox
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

/-!
# Unconditional uniform convergence over the filled Julia set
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
namespace KernelModulus
variable {f g : ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- Uniform convergence on the entire filled set, in arbitrary order,
for each bounded family of tests at the individual depths. -/
public theorem uniform (s : c ∈ M) (h : Family φ B) :
    TendstoUniformlyOn (approx c φ) (vector c φ) atTop (body c) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (body_compact s),
    Metric.tendstoLocallyUniformlyOn_iff]
  intro ε p x q
  obtain ⟨m,δ,d,u,k⟩ := small_radius B (by positivity : 0 < ε/3)
  have a : Tendsto (fun J ↦ approx c φ J x) atTop (𝓝 (vector c φ x)) :=
    (summable_vec s q h).hasSum
  refine ⟨ball x δ ∩ body c,inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ d)) self_mem_nhdsWithin,?_⟩
  filter_upwards [a.eventually (ball_mem_nhds _ (by positivity : 0 < ε/3))] with J b
  intro y z
  have r := (mem_ball.mp z.1).le
  have l := approx_bound s z.2 q h d r u J
  have w := modulus s z.2 q h d r u
  rw [← dist_eq_norm] at w
  have f := mem_ball.mp b
  apply lt_of_le_of_lt (dist_triangle4_right (vector c φ y) (approx c φ J y)
    (vector c φ x) (approx c φ J x))
  linarith [dist_comm (approx c φ J x) (vector c φ x),
    dist_comm (approx c φ J x) (approx c φ J y)]
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
