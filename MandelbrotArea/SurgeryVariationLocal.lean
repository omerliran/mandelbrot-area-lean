module

public import MandelbrotArea.SurgeryVariationApprox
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
# Analyticity of every depth on a neighborhood of each filled point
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

public lemma quotient (c z : ℂ) (f : ℂ → ℂ) :
    HolomorphicTests.advance c f z = z/2 * dslope f c (quad c z) := by
  rw [HolomorphicTests.advance,← sub_smul_dslope f c (quad c z),smul_eq_mul,quad,
    add_sub_cancel_right]
  by_cases e : z = 0
  · simp [e]
  field_simp

public lemma analytic_advance (h : AnalyticAt ℂ f (quad c x)) :
    AnalyticAt ℂ (HolomorphicTests.advance c f) x := by
  rw [funext (fun z ↦ quotient c z f)]
  have a : AnalyticAt ℂ (quad c) x := (analyticAt_id.pow 2).add analyticAt_const
  exact analyticAt_id.div_const.mul (h.dslope.comp a)

public lemma analytic_depth (p : x ∈ body c) (h : DiffContOnCl ℂ f (ball 0 5)) (n : ℕ) :
    AnalyticAt ℂ ((HolomorphicTests.advance c)^[n] f) x := by
  induction n generalizing x with
  | zero =>
    exact h.differentiableOn.analyticOnNhd isOpen_ball x
      (mem_ball_zero_iff.mpr ((show ‖x‖ ≤ 2 from p 0).trans_lt (by norm_num)))
  | succ n ih =>
    rw [iterate_succ_apply']
    exact analytic_advance (ih (forward p))
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
