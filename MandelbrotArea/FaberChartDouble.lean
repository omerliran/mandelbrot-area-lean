module

public import MandelbrotArea.FaberChartTransfer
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
# Sum the component coefficients in any order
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
public lemma combine {α β : Type} {X : Type} [NormedAddCommGroup X] [CompleteSpace X]
    {F : α × β → X} {G : α → X} {x : X} (s : Summable F)
    (h : ∀ i, HasSum (fun j ↦ F (i,j)) (G i)) (t : HasSum G x) : HasSum F x := by
  have E := (s.hasSum.prod_fiberwise h).unique t
  exact E ▸ s.hasSum

public theorem inside_sum (h : ∀ z, AnalyticAt ℂ P z) :
    HasSum (inside P) ((∫ z in MandelbrotArea.M, density P z) -
      ∫ z in exceptional, density P z) := by
  have a := all_charts (full_finite h)
  refine combine ?_ (piece_sum h) a
  apply (summable_prod_of_nonneg (inside_nonneg P)).mpr
  refine ⟨fun U ↦ (piece_sum h U).summable,?_⟩
  exact a.summable.congr fun U ↦ (piece_sum h U).tsum_eq.symm

@[expose] public def cross (P Q : ℂ → ℂ) (x : ↑components × ℕ) :=
  entry (P ∘ extended x.1) (Q ∘ extended x.1) x.2

public lemma cross_le (P Q : ℂ → ℂ) (x : ↑components × ℕ) :
    ‖cross P Q x‖ ≤ inside P x + inside Q x := by
  rw [cross,entry,norm_mul,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le,Complex.norm_conj,inside,inside,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  generalize ‖coeff (P ∘ extended x.1) x.2‖ = r
  generalize ‖coeff (Q ∘ extended x.1) x.2‖ = s
  nlinarith only [sq_nonneg (r-s),sq_nonneg r,sq_nonneg s]

public lemma cross_summable (h : ∀ z, AnalyticAt ℂ P z) (k : ∀ z, AnalyticAt ℂ Q z) :
    Summable (cross P Q) := by
  apply Summable.of_norm_bounded (g:=fun x ↦ inside P x + inside Q x)
  · exact (inside_sum h).summable.add (inside_sum k).summable
  exact cross_le P Q

public lemma cross_component (h : ∀ z, AnalyticAt ℂ P z) (k : ∀ z, AnalyticAt ℂ Q z)
    (U : ↑components) : HasSum (fun j ↦ cross P Q (U,j)) (pairing U.val P Q) := by
  rw [chart_pair h k]
  change HasSum (entry (P ∘ extended U) (Q ∘ extended U)) _
  exact (chart_finite h U).mixed (chart_finite k U)

public theorem cross_sum (h : ∀ z, AnalyticAt ℂ P z) (k : ∀ z, AnalyticAt ℂ Q z) :
    HasSum (cross P Q) (pairing MandelbrotArea.M P Q - pairing exceptional P Q) := by
  have E : HasSum (fun U : ↑components ↦ pairing U.val P Q)
      (pairing MandelbrotArea.M P Q - pairing exceptional P Q) := by
    unfold pairing
    exact all_charts (full_mixed h k)
  exact combine (cross_summable h k) (cross_component h k) E
end Pieces
end
end MandelbrotArea.Faber
