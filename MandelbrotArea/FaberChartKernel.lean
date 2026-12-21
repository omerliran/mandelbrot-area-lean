module

public import MandelbrotArea.FaberChartDouble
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
# The entire coefficient matrix and its exact exceptional defect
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
/-- Exterior Taylor order, or an interior component with its Taylor order. -/
public abbrev Slot := ℕ ⊕ (↑components × ℕ)

@[expose] public def gram (n m : ℕ) : Slot → ℂ :=
  Sum.elim (entry (rest n) (rest m)) (cross (critical n) (critical m))

@[expose] public def square (n : ℕ) : Slot → ℝ :=
  Sum.elim (fun j ↦ π*j*‖coeff (rest n) j‖^2) (inside (critical n))

@[expose] public def defect (n : ℕ) := ∫ z in exceptional, density (critical n) z

public lemma square_nonneg (n : ℕ) (x : Slot) : 0 ≤ square n x := by
  cases x with
  | inl j => change 0 ≤ π*j*‖coeff (rest n) j‖^2;positivity
  | inr p => exact inside_nonneg _ p

public theorem gram_sum (l : m ≤ n) :
    HasSum (gram n m) ((π:ℂ)*(((2^m:ℕ):ℂ)*0^(2^n-2^m:ℕ)) -
      pairing exceptional (critical n) (critical m)) := by
  have a := (dyadic n).series (dyadic m) (Nat.pow_le_pow_right (by decide) l)
  have b := cross_sum (dyadic n).entire (dyadic m).entire
  have E : ∀ x y z : ℂ, x-z=x-y+(y-z) := by intros;ring
  rw [E _ (pairing MandelbrotArea.M (critical n) (critical m)) _]
  exact HasSum.sum (f:=gram n m) a b

public theorem square_sum (n : ℕ) :
    HasSum (square n) (π*(2^n:ℕ) - defect n) := by
  have A : HasSum (fun j : ℕ ↦ π*j*‖coeff (rest n) j‖^2)
      (π*(2^n:ℕ) - ∫ z in MandelbrotArea.M, density (critical n) z) :=
    (orbit_energy n).congr_fun fun _ ↦ by rw [rest_coeff]
  have B := inside_sum (dyadic n).entire
  have E : ∀ x y z : ℝ, x-z=x-y+(y-z) := by intros;ring
  rw [defect,E _ (∫ z in MandelbrotArea.M, density (critical n) z)]
  exact HasSum.sum (f:=square n) A B
end Pieces
end
end MandelbrotArea.Faber
