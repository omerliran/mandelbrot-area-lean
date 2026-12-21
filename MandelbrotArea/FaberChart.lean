module

public import MandelbrotArea.FaberMass
public import MandelbrotArea.RadialSumInversionPush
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
# The cutoff removes the exterior singularity in a neighborhood
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w a b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

@[expose] public def chart (P Q : ℂ → ℂ) (z : ℂ) :=
  if z = 0 then 0 else Faber.pull param (cut P Q) z

public lemma chart_off (h : z ≠ 0) :
    chart P Q =ᶠ[𝓝 z] Faber.pull param (cut P Q) := by
  filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds h] with w e
  exact ite_eq_right e

public lemma chart_small : chart P Q =ᶠ[𝓝 (0:ℂ)] fun _ ↦ 0 := by
  filter_upwards [eventually_nhdsWithin_iff.mp exterior_large] with w e
  by_cases l : w = 0
  · simp [l,chart]
  rw [(chart_off l).eq_of_nhds,Faber.pull,cut_large (e l),zero_mul]

public lemma chart_cont (a : ∀ z, AnalyticAt ℂ P z) (b : ∀ z, AnalyticAt ℂ Q z)
    (h : z ∈ ball (0:ℂ) 1) : ContDiffAt ℝ 1 (chart P Q) z := by
  by_cases e : z = 0
  · subst z
    exact contDiffAt_const.congr_of_eventuallyEq chart_small
  have A := param_analytic _ ⟨h,e⟩
  apply ContDiffAt.congr_of_eventuallyEq _ (chart_off e)
  exact ((cut_cont (a _) (b _)).comp z ((A.contDiffAt (n:=1)).restrict_scalars ℝ)).mul
    ((A.deriv.contDiffAt (n:=1)).restrict_scalars ℝ)

public lemma chart_bar (a : ∀ z, AnalyticAt ℂ P z) (b : ∀ z, AnalyticAt ℂ Q z)
    (h : z ∈ punctured) : bar (chart P Q) z =
    |(fderiv ℝ param z).det| • bar (cut P Q) (param z) := by
  have A := param_analytic _ h
  rw [Complex.fderiv_det A.differentiableAt,abs_sq,
    ← pull_formula ((cut_cont (a _) (b _)).differentiableAt one_ne_zero) A]
  simp only [bar,(chart_off (P:=P) (Q:=Q) h.2).fderiv_eq]
end
end MandelbrotArea.Faber
