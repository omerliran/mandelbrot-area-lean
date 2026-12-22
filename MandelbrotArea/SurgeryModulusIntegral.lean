module

public import MandelbrotArea.SurgeryModulusStep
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
# Cauchy formula on the whole filled Julia set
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

public lemma cont (s : c ∈ M) (p : x ∈ body c) (n : ℕ) :
    ContinuousOn (fun w ↦ field c w n x) (sphere 0 5) := by
  induction n generalizing x with
  | zero =>
    simp only [field_zero]
    refine (continuousOn_id.sub continuousOn_const).inv₀ ?_
    intro w h
    refine sub_ne_zero.mpr fun l ↦ ?_
    have j := HolomorphicTests.radius h
    change w = x at l
    rw [l] at j
    linarith only [j,show ‖x‖ ≤ 2 from p 0]
  | succ n ih =>
    exact (continuousOn_const.mul ((ih (forward p)).sub
      (ih (x:=c) (contains s 0)))).congr fun _ h ↦ next_field s (HolomorphicTests.radius h).ge p n

public lemma circle (s : c ∈ M) (p : x ∈ body c) (h : DiffContOnCl ℂ f (ball 0 5)) (n : ℕ) :
    CircleIntegrable (fun w ↦ field c w n x * f w) 0 5 :=
  ContinuousOn.circleIntegrable (by norm_num)
    ((cont s p n).mul (h.continuousOn_ball.mono sphere_subset_closedBall))

public theorem formula (s : c ∈ M) (p : x ∈ body c) (h : DiffContOnCl ℂ f (ball 0 5)) (n : ℕ) :
    ((2 * π * Complex.I : ℂ)⁻¹ • ∮ w in C(0,5), field c w n x * f w) =
      (HolomorphicTests.advance c)^[n] f x := by
  induction n generalizing x with
  | zero =>
    have d : x ∈ ball (0:ℂ) 5 := mem_ball_zero_iff.mpr
      ((show ‖x‖ ≤ 2 from p 0).trans_lt (by norm_num))
    simp only [field_zero,iterate_zero_apply]
    exact h.two_pi_i_inv_smul_circleIntegral_sub_inv_smul d
  | succ n ih =>
    have e : (∮ w in C(0,5), field c w (n+1) x * f w) =
        ∮ w in C(0,5), (2*x)⁻¹ * (field c w n (quad c x) * f w - field c w n c * f w) := by
      refine circleIntegral.integral_congr (by norm_num) fun w a ↦ ?_
      rw [next_field s (HolomorphicTests.radius a).ge p,mul_assoc,sub_mul]
    have j : c ∈ body c := contains s 0
    rw [e,circleIntegral.integral_const_mul,circleIntegral.integral_sub
      (circle s (forward p) h n) (circle s j h n),iterate_succ_apply',HolomorphicTests.advance,
      ← ih (forward p),← ih j]
    simp only [smul_eq_mul]
    ring
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
