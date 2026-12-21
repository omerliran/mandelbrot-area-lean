module

public import MandelbrotArea.FaberChartConsecutive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Uniform exceptional area control with no degree loss
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Periods (components attracting exceptional components_cover component_open components_disjoint
  component_sub attracting_open exceptional_measurable all_subset critical_bound)
open Periods.Arc (extended)
open Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments (dirichlet one_to_one)
variable {U V : ↑components}
namespace Pieces
public lemma sub : exceptional ⊆ MandelbrotArea.M := sdiff_subset

public lemma finite : volume exceptional ≠ ⊤ := by
  apply measure_ne_top_of_subset sub
  rw [M_eq_multibrot]
  exact isCompact_multibrot.measure_lt_top.ne

public lemma local_finite (n : ℕ) : IntegrableOn (density (critical n)) exceptional :=
  (full_finite (dyadic n).entire).mono_set sub

public lemma defect_nonneg (n : ℕ) : 0 ≤ defect n := integral_nonneg fun _ ↦ sq_nonneg _

public lemma vanishing (e : volume exceptional = 0) (n : ℕ) : defect n = 0 := by
  rw [defect,Measure.restrict_eq_zero.mpr e,integral_zero_measure]

public lemma average (n : ℕ) {x y : ℝ} (a : ∀ c ∈ MandelbrotArea.M,
    1 ≤ x*density (critical n) c + y*density (critical (n+1)) c) :
    volume.real exceptional ≤ x*defect n + y*defect (n+1) := by
  have b := setIntegral_mono_on (integrableOn_const (C:=(1:ℝ)) finite)
    (((local_finite n).const_mul x).add ((local_finite (n+1)).const_mul y))
    exceptional_measurable (fun _ h ↦ a _ (sub h))
  simp only [Pi.add_apply,setIntegral_const,smul_eq_mul,mul_one,
    integral_add ((local_finite n).const_mul x) ((local_finite (n+1)).const_mul y),
    integral_const_mul] at b
  exact b

public theorem control (n : ℕ) :
    volume.real exceptional ≤ 17 * (defect n + defect (n+1)) := by
  rw [mul_add]
  exact average n fun c h ↦ by rw [← mul_add];exact consecutive h n

public theorem weighted (n : ℕ) :
    volume.real exceptional ≤ 20*defect n + 5*defect (n+1) :=
  average n fun _ h ↦ by linarith only [consecutive_weighted h n]
end Pieces
end
end MandelbrotArea.Faber
