module

public import MandelbrotArea.SurgeryJetCutCorrection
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
# Vanishing of every prescribed coefficient of the residual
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
public theorem zeros_first (a : AnalyticAt ℂ f 0) (v : f 0 ≠ 0) (p : i < n) :
    coeff (corrected f n) (i+1) = 0 := by
  have d := a.deriv.fun_div a v
  have t := (primitive_an f n 0).deriv
  apply (mul_eq_zero.mp (show (i+1:ℂ)*coeff (corrected f n) (i+1) = 0 from ?_)).resolve_left
    (by exact_mod_cast Nat.succ_ne_zero i)
  rw [← Reversion.diff,coeff_congr (slope_id a v n) i,
    coeff_mul (d.fun_sub t) (corrected_an a n)]
  apply Finset.sum_eq_zero
  intro j l
  rw [coefficient_sub d t,primitive_diff f (lt_of_le_of_lt
    (Nat.le_of_lt_succ (Finset.mem_range.mp l)) p)]
  change (logarithmic f j - logarithmic f j) * _ = _
  rw [sub_self,zero_mul]

public theorem residual_coeff (a : AnalyticAt ℂ f 0) (v : f 0 ≠ 0) (p : i ≤ n) :
    coeff (fun z ↦ corrected f n z - f 0) i = 0 := by
  rw [coefficient_sub (corrected_an a n) analyticAt_const]
  cases i with
  | zero => rw [Reversion.zero,Reversion.zero,corrected_zero,sub_self]
  | succ i =>
    rw [RadialSum.LogMean.Gap.const_coeff,sub_zero,zeros_first a v p]
end JetCut

end
end MandelbrotArea.Periods.Surgery
