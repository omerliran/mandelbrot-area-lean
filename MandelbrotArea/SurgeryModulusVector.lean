module

public import MandelbrotArea.SurgeryModulusLog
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
# Logarithmic continuity of the horizontal correction on the filled Julia set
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

/-- The horizontal correction on the filled Julia set,
starting with positive iterates of the divided difference operator. -/
@[expose] public def vector (c : ℂ) (φ : ℕ → ℂ → ℂ) (x : ℂ) :=
  ∑' n : ℕ, (HolomorphicTests.advance c)^[n+1] (φ (n+1)) x

public theorem zero_vec (c : ℂ) (φ : ℕ → ℂ → ℂ) : vector c φ 0 = 0 := by
  simp [vector,iterate_succ_apply',HolomorphicTests.advance]

public lemma summable_diff (s : c ∈ M) (p : x ∈ body c) (q : y ∈ body c)
    (h : Family φ B) (e : 0 < δ) (r : dist x y ≤ δ) (k : 7 ≤ 2^m * δ) :
    Summable (fun n ↦ ‖difference c x y φ n‖) :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _) (log_bound s p q h e r k)

public lemma summable_vec (s : c ∈ M) (p : x ∈ body c) (h : Family φ B) :
    Summable (fun n : ℕ ↦ (HolomorphicTests.advance c)^[n+1] (φ (n+1)) x) := by
  have d : dist x 0 ≤ 7 := by
    rw [dist_zero_right]
    exact (show ‖x‖ ≤ 2 from p 0).trans (by norm_num)
  have g := (summable_diff s p (origin s) h (by norm_num : (0:ℝ) < 7) d
    (m:=0) (by norm_num)).of_norm
  apply ((summable_nat_add_iff 1).mpr g).congr
  intro n
  simp only [difference,iterate_succ_apply',HolomorphicTests.advance,
    mul_zero,inv_zero,zero_mul,sub_zero]

public theorem modulus (s : c ∈ M) (p : x ∈ body c) (q : y ∈ body c)
    (h : Family φ B) (e : 0 < δ) (r : dist x y ≤ δ) (k : 7 ≤ 2^m * δ) :
    ‖vector c φ x-vector c φ y‖ ≤ 20480*((m:ℝ)+1)*δ*B := by
  rw [vector,vector,← (summable_vec s p h).tsum_sub (summable_vec s q h)]
  have a := summable_diff s p q h e r k
  exact omit_zero (a:=difference c x y φ) a
    (a.tsum_le_of_sum_le (log_bound s p q h e r k))
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
