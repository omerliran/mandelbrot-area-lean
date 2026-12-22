module

public import MandelbrotArea.SurgeryModulusVector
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
# A quadratic logarithmic error after multiplication by the terminal derivative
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

public theorem vanishes (s : c ∈ M) (h : Family φ B) (e : 0 < δ)
    (r : ‖critical i c‖ ≤ δ) (k : 7 ≤ 2^m * δ) :
    ‖HolomorphicTests.tail c φ i‖ ≤ 20480*((m:ℝ)+1)*δ*B := by
  have g := modulus s (contains s i) (origin s) (h.change (fun n ↦ i+n)) e
    (by rwa [dist_zero_right]) k
  rw [zero_vec,sub_zero] at g
  exact g

public theorem error (s : InfiniteReturns c) (h : Family φ B) (e : 0 < δ)
    (r : ‖critical i c‖ ≤ δ) (k : 7 ≤ 2^m * δ) :
    ‖∑ j ∈ Finset.range (i+1), (dyn c j)⁻¹ *
      (φ j (critical j c) - project c φ j)‖ ≤
      ‖dyn c i‖⁻¹ * (20480*((m:ℝ)+1)*δ*B) := by
  rw [telescope s h,norm_mul,norm_neg,norm_inv]
  exact mul_le_mul_of_nonneg_left (vanishes s.exceptional_mem.1 h e r k) (by positivity)

/-- On multiplying by the next spatial derivative, no inverse derivative remains. -/
public theorem terminal (s : InfiniteReturns c) (h : Family φ B) (e : 0 < δ)
    (r : ‖critical i c‖ ≤ δ) (k : 7 ≤ 2^m * δ) :
    ‖dyn c (i+1)‖ * ‖∑ j ∈ Finset.range (i+1), (dyn c j)⁻¹ *
      (φ j (critical j c) - project c φ j)‖ ≤
      40960*((m:ℝ)+1)*δ^2*B := by
  apply le_trans (mul_le_mul_of_nonneg_left (error s h e r k) (norm_nonneg _))
  have u := norm_ne_zero_iff.mpr (s.nonzero i)
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  calc
    _ = 40960*((m:ℝ)+1)*δ*B*‖critical i c‖ := by field_simp; ring
    _ ≤ 40960*((m:ℝ)+1)*δ*B*δ :=
      mul_le_mul_of_nonneg_left r (by have := h.nonneg; positivity)
    _ = _ := by ring
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
