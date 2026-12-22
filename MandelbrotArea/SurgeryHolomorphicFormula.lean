module

public import MandelbrotArea.SurgeryHolomorphicContour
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
# A Cauchy formula for the iterated divided differences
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
variable {f g : ℂ → ℂ}
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public lemma integrable (s : c ∈ M) (h : DiffContOnCl ℂ f (ball 0 5)) (n i : ℕ) :
    CircleIntegrable (fun w ↦ charge c w n i * f w) 0 5 :=
  ContinuousOn.circleIntegrable (by norm_num)
    ((continuous_charge s n i).mul (h.continuousOn_ball.mono sphere_subset_closedBall))

public theorem contour (s : c ∈ M) (h : DiffContOnCl ℂ f (ball 0 5)) (n i : ℕ) :
    ((2 * π * Complex.I : ℂ)⁻¹ • ∮ w in C(0,5), charge c w n i * f w) =
      row c f n i := by
  induction n generalizing i with
  | zero =>
    have d : critical i c ∈ ball 0 5 := mem_ball_zero_iff.mpr
      ((critical_bound s i).trans_lt (by norm_num))
    simp only [charge_zero,row_zero]
    exact h.two_pi_i_inv_smul_circleIntegral_sub_inv_smul d
  | succ n ih =>
    have e : (∮ w in C(0,5), charge c w (n+1) i * f w) =
        ∮ w in C(0,5), (2*critical i c)⁻¹ *
          (charge c w n (i+1) * f w - charge c w n 0 * f w) := by
      refine circleIntegral.integral_congr (by norm_num) fun w a ↦ ?_
      rw [next_charge s (radius a).ge,mul_assoc,sub_mul]
    rw [e,circleIntegral.integral_const_mul,circleIntegral.integral_sub
      (integrable s h n (i+1)) (integrable s h n 0),row_succ,← ih,← ih]
    simp only [smul_eq_mul]
    ring
end HolomorphicTests
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
