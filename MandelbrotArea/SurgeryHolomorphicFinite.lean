module

public import MandelbrotArea.SurgeryHolomorphicFormula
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
# Uniform estimates on all finite combinations of divided differences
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

public lemma combination (s : c ∈ M) (h : ∀ n, DiffContOnCl ℂ (φ n) (ball 0 5)) (i : ℕ)
    (J : Finset ℕ) (b : ℕ → ℂ) :
    ((2 * π * Complex.I : ℂ)⁻¹ • ∮ w in C(0,5),
        ∑ n ∈ J, b n * (charge c w n i * φ n w)) =
      ∑ n ∈ J, b n * row c (φ n) n i := by
  have p (n) : CircleIntegrable (fun w ↦ b n * (charge c w n i * φ n w)) 0 5 :=
    ContinuousOn.circleIntegrable (by norm_num)
      (continuousOn_const.mul ((continuous_charge s n i).mul
        ((h n).continuousOn_ball.mono sphere_subset_closedBall)))
  rw [circleIntegral.integral_fun_sum (f:=fun n w ↦ b n * (charge c w n i * φ n w))
    (fun n _ ↦ p n),Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [circleIntegral.integral_const_mul,← contour s (h n)]
  simp only [smul_eq_mul]
  ring

public lemma control (s : c ∈ M) (h : ∀ n, DiffContOnCl ℂ (φ n) (ball 0 5))
    (p : ∀ n, ∀ z ∈ sphere (0:ℂ) 5, ‖φ n z‖ ≤ B) (i : ℕ) (J : Finset ℕ)
    (b : ℕ → ℂ) (u : ∀ n, ‖b n‖ ≤ 1) :
    ‖∑ n ∈ J, b n * row c (φ n) n i‖ ≤ 35840 * B := by
  rw [← combination s h,show 35840 * B = 5 * (7168 * B) by ring]
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by norm_num)
  intro w e
  have v := total s (radius e).ge J i
  rw [radius e] at v
  refine (norm_sum_le _ _).trans ?_
  have g : ∑ n ∈ J, ‖charge c w n i‖ ≤ 7168 := by linarith only [v]
  have H : 0 ≤ B := (norm_nonneg _).trans (p 0 w e)
  apply le_trans _ (mul_le_mul_of_nonneg_right g H)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [norm_mul,norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (u n)).trans
    (mul_le_mul_of_nonneg_left (p n w e) (norm_nonneg _))
end HolomorphicTests
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
