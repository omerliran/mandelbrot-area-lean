module

public import MandelbrotArea.FaberExterior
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
# A compactly supported one-form agreeing on the full parameter set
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

@[expose] public def cutoff : ContDiffBump (0:ℂ) := ⟨9,10,by norm_num,by norm_num⟩

@[expose] public def cut (P Q : ℂ → ℂ) (z : ℂ) := (cutoff z:ℂ)*form P Q z

public lemma cut_cont (a : AnalyticAt ℂ P z) (b : AnalyticAt ℂ Q z) :
    ContDiffAt ℝ 1 (cut P Q) z :=
  (Complex.ofRealCLM.contDiff.contDiffAt.comp z
    (cutoff.contDiff (n:=1)).contDiffAt).mul (form_cont a b)

public lemma cut_large (e : 10 ≤ ‖z‖) : cut P Q z = 0 := by
  rw [cut,cutoff.zero_of_le_dist (by rw [dist_zero_right];exact e)]
  simp

public lemma cut_local (e : ‖z‖ < 9) : cut P Q =ᶠ[𝓝 z] form P Q := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds e)] with w p
  rw [cut,cutoff.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr p.le)]
  simp

public lemma cut_finite (a : ∀ z, AnalyticAt ℂ P z) (b : ∀ z, AnalyticAt ℂ Q z) :
    Integrable (bar (cut P Q)) := by
  have H : Continuous (bar (cut P Q)) :=
    continuous_iff_continuousAt.mpr fun z ↦ bar_cont (cut_cont (a z) (b z))
  apply H.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) 10)
  intro z u
  rw [mem_closedBall_zero_iff]
  by_contra! e
  have E : cut P Q =ᶠ[𝓝 z] fun _ ↦ (0:ℂ) :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds e)).mono fun _ l ↦ cut_large l.le
  apply u
  simp [bar,E.fderiv_eq]
end
end MandelbrotArea.Faber
