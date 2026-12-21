module

public import MandelbrotArea.SurgeryTurnLoss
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
# Reducing an orbit on prescribed rays to a real recurrence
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

/-- An orbit contained in prescribed rays has a scalar quadratic recurrence
whose coefficients depend only on the current and next directions. -/
@[expose] public def rayStep (c u v : ℂ) (r : ℝ) :=
  (conj v * u^2).re * r^2 + (conj v*c).re

public lemma polar (h : ‖u i‖=1) (e : x=u i * (‖x‖:ℂ)) :
    (conj (u i) * x).re = ‖x‖ := by
  calc
    _ = (conj (u i) * (u i * (‖x‖:ℂ))).re :=
      congrArg (fun z ↦ (conj (u i) * z).re) e
    _ = _ := by
      rw [← mul_assoc,mul_comm (conj (u i)),Complex.mul_conj,Complex.normSq_eq_norm_sq,
        h,one_pow,Complex.ofReal_one,one_mul,Complex.ofReal_re]

public lemma ray (b : ∀ i, ‖u i‖=1)
    (h : ∀ i, point c x i=u i*(‖point c x i‖:ℂ)) (i : ℕ) :
    ‖point c x (i+1)‖ = rayStep c (u i) (u (i+1)) ‖point c x i‖ := by
  rw [← polar (b _) (h (i+1))]
  have D : point c x (i+1) = (u i * (‖point c x i‖:ℂ))^2 + c := by
    rw [← h]
    exact iterate_succ_apply' (quad c) i x
  rw [D,mul_pow,mul_add,← mul_assoc,Complex.add_re,← Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  simp [rayStep]
end TurningGap
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
