module

public import MandelbrotArea.FaberOrbit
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
# A summable partition into all attracting components and the exceptional residual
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
public lemma full_finite (h : ∀ z, AnalyticAt ℂ P z) :
    IntegrableOn (density P) MandelbrotArea.M :=
  (density_cont (u:=P) (fun z _ ↦ h z)).integrableOn_compact
    (by rw [M_eq_multibrot];exact isCompact_multibrot)

public lemma full_mixed (h : ∀ z, AnalyticAt ℂ P z) (k : ∀ z, AnalyticAt ℂ Q z) :
    IntegrableOn (fun z ↦ conj (deriv P z)*deriv Q z) MandelbrotArea.M :=
  product_finite (fun z _ ↦ h z) (fun z _ ↦ k z) Periods.M_measurable
    (full_finite h) (full_finite k)

public lemma disjoint : Pairwise (Function.onFun Disjoint (fun U : ↑components ↦ U.val)) :=
  fun U V e ↦ components_disjoint U.property V.property (fun w ↦ e (Subtype.ext w))

public lemma all_charts {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℂ → X} (h : IntegrableOn F MandelbrotArea.M) :
    HasSum (fun U : ↑components ↦ ∫ z in U.val, F z)
      ((∫ z in MandelbrotArea.M, F z) - ∫ z in exceptional, F z) := by
  have t : attracting ⊆ MandelbrotArea.M := all_subset
  have E : (∫ z in exceptional, F z) =
      (∫ z in MandelbrotArea.M, F z) - ∫ z in attracting, F z :=
    setIntegral_sdiff attracting_open.measurableSet h t
  rw [E,sub_sub_cancel,← components_cover]
  exact hasSum_integral_iUnion (fun i ↦ (component_open i.property).measurableSet)
    disjoint (by rw [components_cover];exact h.mono_set t)
end Pieces
end
end MandelbrotArea.Faber
