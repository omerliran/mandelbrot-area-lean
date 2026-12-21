module

public import MandelbrotArea.TraceWideApprox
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

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# A tube bound for every Borel target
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
namespace Wide
open Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ}

open Weak
variable {μ : Space} {B : ℝ≥0∞}

public lemma integrable_target (v : Integrable f ((μ : Measure (ℂ × ℂ)).map Prod.fst))
    (A : ∀ {g : ℂ → ℂ}, Continuous g → (μ : Measure (ℂ × ℂ)) (near S g r) ≤ B) :
    (μ : Measure (ℂ × ℂ)) (near S f r) ≤ B := by
  obtain ⟨g,C,D⟩ := continuous_approx v
  apply stable_bound (V:=fun i ↦ near S (g i) r) _ (fun i ↦ A (C i))
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable D] with x w u
  have p := (tendsto_const_nhds (x:=x.2)).dist w
  filter_upwards [p.eventually (gt_mem_nhds u.2)] with i b using ⟨u.1,b⟩

public lemma measurable_target (v : Measurable f)
    (A : ∀ {g : ℂ → ℂ}, Continuous g → (μ : Measure (ℂ × ℂ)) (near S g r) ≤ B) :
    (μ : Measure (ℂ × ℂ)) (near S f r) ≤ B := by
  let g (i : ℕ) := {c | ‖f c‖ ≤ (i:ℝ)}.indicator f
  have I (i : ℕ) : Integrable (g i) ((μ : Measure (ℂ × ℂ)).map Prod.fst) := by
    apply Integrable.of_bound
      (v.indicator (measurableSet_le v.norm measurable_const)).aestronglyMeasurable i
    apply Eventually.of_forall
    intro c
    by_cases b : ‖f c‖ ≤ (i:ℝ)
    · rwa [indicator_of_mem (show c ∈ {c | ‖f c‖ ≤ (i:ℝ)} from b)]
    rw [indicator_of_notMem (show c ∉ {c | ‖f c‖ ≤ (i:ℝ)} from b),norm_zero]
    positivity
  apply stable_bound (V:=fun i ↦ near S (g i) r) _ (fun i ↦ integrable_target (I i) A)
  apply Eventually.of_forall
  intro x u
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ‖f x.1‖)] with i b
  refine ⟨u.1,?_⟩
  unfold g
  rw [indicator_of_mem (show x.1 ∈ {c | ‖f c‖ ≤ (i:ℝ)} from b)]
  exact u.2

public theorem all_targets : ∀ᶠ h : ℕ in atTop, ∀ {μ : Space}, Limit μ →
    ∀ {f : ℂ → ℂ}, Measurable f →
      (μ : Measure (ℂ × ℂ)) (near (ball 0 3) f (radius h)) ≤
        2 * (ENNReal.ofReal (envelope h)*NNReal.pi ^ 2) := by
  filter_upwards [estimate] with h A
  intro μ H f v
  exact measurable_target v (A H)
end Wide
end Tube

end
end MandelbrotArea.Periods.Backward
