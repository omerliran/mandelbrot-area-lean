module

public import MandelbrotArea.SurgeryModulusSolve
public import MandelbrotArea.SurgeryHybridFamily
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
# Common modulus for finite sums of arbitrary positive depths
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

/-- Finite sums over arbitrary sets of positive depths. -/
@[expose] public def approx (c : ℂ) (φ : ℕ → ℂ → ℂ) (J : Finset ℕ) (z : ℂ) :=
  ∑ n ∈ J, (HolomorphicTests.advance c)^[n+1] (φ (n+1)) z

public theorem approx_bound (s : c ∈ M) (p : x ∈ body c) (q : y ∈ body c)
    (h : Family φ B) (e : 0 < δ) (r : dist x y ≤ δ) (k : 7 ≤ 2^m * δ) (J : Finset ℕ) :
    dist (approx c φ J x) (approx c φ J y) ≤ 20480*((m:ℝ)+1)*δ*B := by
  have a := log_bound s p q h e r k (J.image Nat.succ)
  rw [Finset.sum_image (fun _ _ _ _ y ↦ Nat.succ.inj y)] at a
  rw [dist_eq_norm,approx,approx,← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans a

public lemma small_radius (B : ℝ) (p : 0 < ε) :
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ 7 ≤ 2^m*δ ∧ 20480*((m:ℝ)+1)*δ*B < ε := by
  have v := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)
  have w := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ)<2)
  have t := ((v.add w).const_mul (20480*7)).mul_const B
  rw [zero_add,mul_zero,zero_mul] at t
  obtain ⟨m,l⟩ := (t.eventually (gt_mem_nhds p)).exists
  refine ⟨m,7/2^m,by positivity,by rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^m ≠ 0)],?_⟩
  convert l using 1
  ring
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
