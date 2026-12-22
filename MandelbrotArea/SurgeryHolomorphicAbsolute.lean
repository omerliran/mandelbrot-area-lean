module

public import MandelbrotArea.SurgeryHolomorphicFinite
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
# Absolute bounds uniform over time-dependent holomorphic functions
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
open ExteriorKernel
namespace HolomorphicTests
variable {f g : ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- Uniform envelope, allowing a different test at every time. -/
public structure Family (φ : ℕ → ℂ → ℂ) (B : ℝ) : Prop where
  analytic : ∀ n, DiffContOnCl ℂ (φ n) (ball 0 5)
  bound : ∀ n, ∀ z ∈ sphere (0:ℂ) 5, ‖φ n z‖ ≤ B

public lemma Family.nonneg (h : Family φ B) : 0 ≤ B :=
  (norm_nonneg _).trans (h.bound 0 5 (by simp))

public lemma Family.change (h : Family φ B) (N : ℕ → ℕ) :
    Family (fun n ↦ φ (N n)) B :=
  ⟨fun _ ↦ h.analytic _,fun _ ↦ h.bound _⟩

public theorem absolute_sum (s : c ∈ M) (h : Family φ B) (i : ℕ) (J : Finset ℕ) :
    ∑ n ∈ J, ‖row c (φ n) n i‖ ≤ 35840 * B := by
  have g := control s h.analytic h.bound i J
    (fun n ↦ direction (row c (φ n) n i)) (fun _ ↦ direction_norm _)
  simp_rw [direction_eq] at g
  rwa [← Complex.ofReal_sum,Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at g

public theorem weighted (s : c ∈ M) (h : Family φ B) (i : ℕ) :
    Summable (fun n ↦ ‖row c (φ n) n i‖) :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _) (absolute_sum s h i)

public theorem finite (s : c ∈ M) (h : Family φ B) (i : ℕ) :
    (∑' n, ‖row c (φ n) n i‖) ≤ 35840 * B :=
  (weighted s h i).tsum_le_of_sum_le (absolute_sum s h i)
end HolomorphicTests
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
