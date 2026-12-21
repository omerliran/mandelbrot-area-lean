module

public import MandelbrotArea.SurgerySharpDisk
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
# Adjacent inverse derivatives align only on the nonnegative real axis
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {M : ℝ} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
namespace TurningGap
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- Exact loss when pairing adjacent inverse derivatives. -/
@[expose] public def loss (z : ℂ) := 1 + 2*‖z‖ - ‖1+2*z‖

public lemma loss_nonneg (z : ℂ) : 0 ≤ loss z := by
  simpa only [loss,sub_nonneg,norm_one,norm_mul,Complex.norm_two] using
    norm_add_le (1:ℂ) (2*z)

public lemma loss_zero (h : loss z = 0) : z = (‖z‖:ℂ) := by
  have m : ‖z‖^2 = z.re*z.re+z.im*z.im := by
    rw [Complex.sq_norm,Complex.normSq_apply]
  have g := congrArg (fun t : ℝ ↦ t^2) (sub_eq_zero.mp h)
  change (1+2*‖z‖)^2 = ‖1+2*z‖^2 at g
  rw [Complex.sq_norm,Complex.normSq_apply] at g
  simp only [Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,Complex.one_re,
    Complex.one_im,Complex.re_ofNat,Complex.im_ofNat] at g
  have y : z.re = ‖z‖ := by linarith only [g,m]
  rw [y] at m
  apply Complex.ext
  · rw [y,Complex.ofReal_re]
  rw [Complex.ofReal_im]
  nlinarith only [m]

public lemma loss_cont : Continuous loss := by
  unfold loss
  fun_prop
end TurningGap
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
