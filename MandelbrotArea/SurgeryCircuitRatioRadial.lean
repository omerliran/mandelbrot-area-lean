module

public import MandelbrotArea.SurgeryCircuitRatioSquare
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
# Integration of the sharp logarithmic cost
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace CircuitRatio
open Real (circleAverage)
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- Integration of a logarithmic lower bound. The loss of one half is exact. -/
public theorem radial (p : 0 < R) (j : 0 < A) (h : Continuous U)
    (b : ∀ t, 0 < t → t < R → K * Real.log (t * A) ≤ circleAverage U c t) :
    R^2*π*K*(Real.log (R*A)-1/2) ≤ ∫ z in ball c R, U z := by
  have w : Continuous (circleAverage U c) := Real.Continuous.circleAverage h
  have u : IntervalIntegrable (fun x ↦ Real.log A) volume 0 (R^2) := intervalIntegrable_const
  have v := (intervalIntegral.intervalIntegrable_log' (a:=0) (b:=R^2)).const_mul (1/2)
  rw [disk_sq c p h]
  have q : Continuous (fun x ↦ π * circleAverage U c (Real.sqrt x)) := by fun_prop
  refine le_trans ?_ (intervalIntegral.integral_mono_on_of_le_Ioo (sq_nonneg R)
    ((u.add v).const_mul (π*K)) (q.intervalIntegrable _ _) ?_)
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add u v,
      intervalIntegral.integral_const_mul,integral_log_from_zero,
      intervalIntegral.integral_const,smul_eq_mul,Real.log_pow,Real.log_mul p.ne' j.ne']
    norm_num
    exact le_of_eq (by ring)
  intro x hx
  have y := b (Real.sqrt x) (Real.sqrt_pos.mpr hx.1) ((Real.sqrt_lt hx.1.le p.le).mpr hx.2)
  rw [Real.log_mul (Real.sqrt_pos.mpr hx.1).ne' j.ne',Real.log_sqrt hx.1.le] at y
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left y Real.pi_pos.le)
  ring
end CircuitRatio

end
end MandelbrotArea.Periods.Surgery
