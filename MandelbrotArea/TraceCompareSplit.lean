module

public import MandelbrotArea.TraceCompareArea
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Exact decomposition of the trace and null parameter sets
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Compare
open Weak Green Directional Fiber
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

public lemma split_model (n : ℕ) :
    model n = component unit_coord n + component unit_fiber n +
      (component unit_coord n + component unit_fiber n) := by
  apply FiniteMeasure.toMeasure_injective
  rw [model_eq,FiniteMeasure.toMeasure_add,FiniteMeasure.toMeasure_add]
  change approx n =
    Directional.sequence Directional.coord n + Directional.sequence fiber n +
      (Directional.sequence Directional.coord n + Directional.sequence fiber n)
  let a := fun x ↦ ENNReal.ofReal (portion Directional.coord n x)
  let b := fun x ↦ ENNReal.ofReal (portion fiber n x)
  have A : Measurable a := (continuous_portion _ _).measurable.ennreal_ofReal
  have B : Measurable b := (continuous_portion _ _).measurable.ennreal_ofReal
  have T : (fun x ↦ ENNReal.ofReal (density n x)) = a+b+(a+b) := by
    ext x
    simp only [Pi.add_apply,a,b]
    have p := Directional.positive Directional.coord n x
    have q := Directional.positive fiber n x
    rw [← ENNReal.ofReal_add p q,← ENNReal.ofReal_add (add_nonneg p q) (add_nonneg p q)]
    congr 1
    rw [portion_eq,portion_eq,Directional.coord,fiber,Green.left,Green.right,density]
    unfold Green.poly
    ring
  unfold approx Directional.sequence
  rw [T,withDensity_add_left (A.add B),withDensity_add_left A,
    Measure.restrict_add,Measure.restrict_add]
  rfl

public theorem decomposition (H : System μ V) :
    (μ : Measure P) = (horiz V + vert V) + (horiz V + vert V) := by
  obtain ⟨L,l,_,w,D⟩ := H.joint
  have Z := (D Directional.coord unit_coord).add (D fiber unit_fiber)
  have E := Z.add Z
  simp_rw [← split_model] at E
  rw [tendsto_nhds_unique w E,FiniteMeasure.toMeasure_add,FiniteMeasure.toMeasure_add]

public theorem null_above (H : System μ V) (s : S ⊆ ball 0 3) (v : volume S = 0) :
    (μ : Measure P) (S ×ˢ (univ : Set ℂ)) = 0 := by
  have z := project (S:=S) H
  rw [v,mul_zero,nonpos_iff_eq_zero] at z
  have w := null H (fun _ k ↦ s k.1) z
  rw [decomposition H,Measure.add_apply,Measure.add_apply,w,z,add_zero,add_zero]
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
