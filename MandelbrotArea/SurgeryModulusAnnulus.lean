module

public import MandelbrotArea.SurgeryModulusMin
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

/-!
# A uniform estimate on a single annulus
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

variable {ι : Type*} {I : Finset ι} {X : ι → ℂ} {D : ι → ℝ}

/-- Each annulus costs the same multiple of the displacement. -/
public lemma annulus (e : 0 < δ) (a : 0 < R)
    (p : ∀ i ∈ I, 0 < D i) (b : ∀ i ∈ I, D i ≤ dist z (X i))
    (h : ∀ i ∈ I, dist z (X i) ≤ 2*R) (r : ∀ i ∈ I, R < dist z (X i))
    (d : (I : Set ι).PairwiseDisjoint fun i ↦ ball (X i) (D i)) :
    ∑ i ∈ I, (D i)^2 * price δ (dist z (X i)) ≤ 16*δ := by
  have m := squares (by positivity) p b h d
  calc
    _ ≤ ∑ i ∈ I, (D i)^2 * (δ/R^2) := by
      refine Finset.sum_le_sum fun i j ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      apply le_trans (min_le_right ..)
      exact div_le_div_of_nonneg_left e.le (by positivity) (by gcongr; exact (r i j).le)
    _ ≤ (2*(2*R))^2 * (δ/R^2) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right m (by positivity)
    _ = 16*δ := by field_simp; ring
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
