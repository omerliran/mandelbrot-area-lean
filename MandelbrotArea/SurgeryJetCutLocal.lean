module

public import MandelbrotArea.SurgeryJetCutRemove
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
# Local logarithmic growth from a disk integral
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace JetCut
open Real (circleAverage)
open CircuitJet
open RadialSum.LogMean.Variance (monomial)
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- The logarithmic size at a point is controlled on a disk centered there. -/
public theorem log_point (a : ∀ y, AnalyticAt ℂ f y) (p : 0 < R)
    (v : f c ≠ 0) (j : f x ≠ 0) (h : Continuous U)
    (b : ∀ z ∈ ball x R, ‖f z‖^2 ≤ ‖f c‖^2 * Real.exp (U z)) :
    R^2*π * Real.log (‖f x‖^2/‖f c‖^2) ≤ ∫ z in ball x R, U z := by
  let F := fun z ↦ (f z / f x)^2
  have m : F x = 1 := by simp [F,div_self j]
  have s := norm_pos_iff.mpr j
  have t := norm_pos_iff.mpr v
  let k := Real.log (‖f x‖^2/‖f c‖^2)
  have e : ∀ z ∈ ball x R, ‖F z‖ * Real.exp k ≤ Real.exp (U z) := by
    intro z y
    rw [show Real.exp k = ‖f x‖^2/‖f c‖^2 from Real.exp_log (by positivity)]
    unfold F
    rw [norm_pow,norm_div,div_pow,div_mul_div_cancel₀ (by positivity)]
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact b z y
  have d := discard (fun z ↦ ((a z).div_const).pow 2) m continuous_const h e
  rw [setIntegral_const,measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal p.le,ENNReal.coe_toReal,NNReal.coe_real_pi,
    smul_eq_mul] at d
  exact d
end JetCut

end
end MandelbrotArea.Periods.Surgery
