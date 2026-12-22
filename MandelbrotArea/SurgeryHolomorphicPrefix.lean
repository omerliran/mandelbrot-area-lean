module

public import MandelbrotArea.SurgeryHolomorphicLift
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
# A uniform asymptotic identity for unmasked prefixes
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

/-- The full prefix identity, with just one boundary term. -/
public theorem telescope (s : InfiniteReturns c) (h : Family φ B) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), (dyn c i)⁻¹ * (φ i (critical i c) - project c φ i)) =
      -(dyn c n)⁻¹ * tail c φ n := by
  have v (i) : φ i (critical i c) - project c φ i =
      Obstruction.transfer c (tail c φ) i - tail c φ i := by
    linear_combination reduction s.exceptional_mem.1 h i
  simp_rw [v]
  induction n with
  | zero => simp [Obstruction.transfer]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,mul_sub,transferred s]
    ring

/-- Uniform in the choice of functions at all times, including the ones after n. -/
public theorem small (s : InfiniteReturns c) (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {φ : ℕ → ℂ → ℂ}, Family φ 1 →
      ‖∑ i ∈ Finset.range (n+1), (dyn c i)⁻¹ * (φ i (critical i c) - project c φ i)‖ ≤
        ε * Renorm.weights c n := by
  filter_upwards [Surgery.RootFloor.Diffuse.single s
    (show 0 < ε / 35840 by positivity)] with n hn
  intro φ h
  rw [telescope s h,norm_mul,norm_neg,norm_inv]
  apply le_trans (mul_le_mul (hn n le_rfl) (tail_bound s.exceptional_mem.1 h n)
    (norm_nonneg _) (mul_nonneg (by positivity) (Renorm.weights_pos _ _).le))
  exact le_of_eq (by ring)
end HolomorphicTests
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
