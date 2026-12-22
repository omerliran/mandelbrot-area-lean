module

public import MandelbrotArea.SurgeryModulusBudget
public import MandelbrotArea.SurgeryModulusDifference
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
# An absolute logarithmic continuity estimate on the filled Julia set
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

@[expose] public def difference (c x y : ℂ) (φ : ℕ → ℂ → ℂ) (n : ℕ) :=
  (HolomorphicTests.advance c)^[n] (φ n) x - (HolomorphicTests.advance c)^[n] (φ n) y

public theorem control_sum (s : c ∈ M) (p : x ∈ body c) (q : y ∈ body c)
    (h : Family φ B) (e : 0 < δ) (r : dist x y ≤ δ) (k : 7 ≤ 2^m * δ)
    (J : Finset ℕ) (b : ℕ → ℂ) (u : ∀ n, ‖b n‖ ≤ 1) :
    ‖∑ n ∈ J, b n * difference c x y φ n‖ ≤ 20480*((m:ℝ)+1)*δ*B := by
  unfold difference
  rw [← family s p q h,
    show 20480*((m:ℝ)+1)*δ*B = 5 * (4096*((m:ℝ)+1)*δ*B) by ring]
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by norm_num)
  intro w v
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (bound s (HolomorphicTests.radius v) p q e r k J) h.nonneg)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [norm_mul,norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (u n)).trans
    (mul_le_mul_of_nonneg_left (h.bound n w v) (norm_nonneg _))

public theorem log_bound (s : c ∈ M) (p : x ∈ body c) (q : y ∈ body c)
    (h : Family φ B) (e : 0 < δ) (r : dist x y ≤ δ) (k : 7 ≤ 2^m * δ)
    (J : Finset ℕ) :
    ∑ n ∈ J, ‖difference c x y φ n‖ ≤ 20480*((m:ℝ)+1)*δ*B := by
  have z := control_sum s p q h e r k J (fun n ↦ direction (difference c x y φ n))
    (fun _ ↦ direction_norm _)
  simp_rw [direction_eq] at z
  rwa [← Complex.ofReal_sum,Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at z
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
