module

public import MandelbrotArea.SurgeryVariationLocal
public import MandelbrotArea.SurgeryVariationUniform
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
# Holomorphic correction and termwise differentiation on the filled interior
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

public lemma approx_differentiable (h : Family φ B) (J : Finset ℕ) :
    DifferentiableOn ℂ (approx c φ J) (interior (body c)) := by
  apply DifferentiableOn.fun_sum
  intro n _ x q
  exact (analytic_depth (interior_subset q) (h.analytic _) _).differentiableAt.differentiableWithinAt

/-- On the filled interior the vector is holomorphic. -/
public theorem analytic_vector (s : c ∈ M) (h : Family φ B) :
    AnalyticOnNhd ℂ (vector c φ) (interior (body c)) :=
  (((uniform s h).tendstoLocallyUniformlyOn.mono interior_subset).differentiableOn
    (Eventually.of_forall (approx_differentiable h)) isOpen_interior).analyticOnNhd isOpen_interior

public theorem uniform_deriv (s : c ∈ M) (h : Family φ B) :
    TendstoLocallyUniformlyOn (deriv ∘ approx c φ) (deriv (vector c φ)) atTop
      (interior (body c)) :=
  ((uniform s h).tendstoLocallyUniformlyOn.mono interior_subset).deriv
    (Eventually.of_forall (approx_differentiable h)) isOpen_interior

public theorem termwise (s : c ∈ M) (h : Family φ B) (p : x ∈ interior (body c)) :
    HasSum (fun n ↦ deriv ((HolomorphicTests.advance c)^[n+1] (φ (n+1))) x)
      (deriv (vector c φ) x) := by
  apply ((uniform_deriv s h).tendsto_at p).congr'
  refine Eventually.of_forall (fun J ↦ ?_)
  change deriv (approx c φ J) x = _
  exact (HasDerivAt.fun_sum
    (fun i _ ↦ (analytic_depth (interior_subset p) (h.analytic (i+1)) (i+1)).differentiableAt.hasDerivAt)
    (u:=J)).deriv
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
