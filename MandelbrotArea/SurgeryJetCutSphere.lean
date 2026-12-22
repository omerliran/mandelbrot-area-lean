module

public import MandelbrotArea.SurgeryJetCutInterior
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
# From a logarithmic disk integral to a uniform norm bound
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
public lemma radius_pull (c z : ℂ) (p : 0 < R) :
    dist (c+(R:ℂ)*z) c = ‖z‖*R := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le,
    mul_comm]

public theorem sphere_bound (a : ∀ y, AnalyticAt ℂ f y) (p : 0 < R)
    (v : f c ≠ 0) (h : Continuous U) (q : s < 1)
    (b : ∀ z ∈ ball c R, ‖f z‖^2 ≤ ‖f c‖^2 * Real.exp (U z) ∧ 0 ≤ U z)
    (d : (∫ z in ball c R, U z) ≤ R^2*π*L) (m : ‖z‖ ≤ s) :
    ‖pull f c R z‖ ≤ ‖f c‖ * Real.exp (L/(1-s)^2/2) := by
  let x := c+(R:ℂ)*z
  change ‖f x‖ ≤ _
  by_cases j : f x = 0
  · rw [j,norm_zero]
    positivity
  have i : dist x c ≤ s*R := by
    rw [show x = _ from rfl,radius_pull c z p]
    exact mul_le_mul_of_nonneg_right m p.le
  have t := log_inside a p v h q b d i j
  rw [← div_le_iff₀' (norm_pos_iff.mpr v),← Real.log_le_iff_le_exp
    (div_pos (norm_pos_iff.mpr j) (norm_pos_iff.mpr v))]
  rw [← div_pow,Real.log_pow] at t
  push_cast at t
  linarith only [t]
end JetCut

end
end MandelbrotArea.Periods.Surgery
