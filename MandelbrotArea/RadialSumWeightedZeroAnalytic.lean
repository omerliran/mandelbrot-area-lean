module

import Mathlib.Analysis.Analytic.Polynomial

public import MandelbrotArea.RadialSumWeightedZeroPair
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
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
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Exclusion of affine numerators with an arbitrary analytic denominator
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
namespace Zeros

public theorem analytic : AnalyticOnNhd ℝ (value C) (Ioo (-1 : ℝ) 1) := by
  have d : DifferentiableOn ℂ F (ball 0 1) :=
    fun _ a ↦ (on_disk (mem_ball_zero_iff.mp a)).differentiableWithinAt
  have h : AnalyticOnNhd ℝ F (ball 0 1) := (d.analyticOnNhd isOpen_ball).restrictScalars
  have c := h.comp (Complex.ofRealCLM.analyticOnNhd (Ioo (-1 : ℝ) 1))
    (fun _ a ↦ mem_ball_zero_iff.mpr (disk a))
  have r := (Complex.reCLM.analyticOnNhd univ).comp c (mapsTo_univ _ _)
  have u : Complex.reCLM ∘ F ∘ Complex.ofRealCLM = value C := by
    funext t
    change (F t).re = value C t
    rw [real_eq,Complex.ofReal_re]
  rwa [u] at r

/-- Even a local formula on positive weights forces the negative root to
appear in the numerator if the denominator is real analytic on the interval. -/
public theorem no_local_fraction (v : volume.real attracting ≤ 1.50714139)
    {D : ℝ → ℝ} (d : AnalyticOnNhd ℝ D (Ioo (-1 : ℝ) 1)) (h : D 0 ≠ 0)
    {u : ℝ} (a : 0 < u) (b : u ≤ 1) :
    ¬ ∀ t ∈ Ioo (0 : ℝ) u, D t*change t = α+t*β := by
  intro e
  apply no_linear (α:=α) (β:=β) v h
  have k : AnalyticOnNhd ℝ (fun t ↦ α+t*β) (Ioo (-1 : ℝ) 1) := by fun_prop
  have w : u/2 ∈ Ioo (0 : ℝ) u := by constructor <;> linarith
  have m : u/2 ∈ Ioo (-1 : ℝ) 1 := by constructor <;> linarith
  have j := (d.mul analytic).eqOn_of_preconnected_of_eventuallyEq k isPreconnected_Ioo m
    (by
      filter_upwards [isOpen_Ioo.mem_nhds w] with t i
      exact (congrArg (D t * ·) (agrees i.1.le (i.2.le.trans b))).trans (e t i))
  exact fun _ x ↦ j x

public theorem no_polynomial (v : volume.real attracting ≤ 1.50714139)
    (D : Polynomial ℝ) (h : D.eval 0 ≠ 0) :
    ¬ ∀ t ∈ Icc (0 : ℝ) 1, D.eval t * change t = α+t*β := by
  intro e
  apply no_local_fraction (α:=α) (β:=β) (D:=fun t ↦ D.eval t) v _ h zero_lt_one le_rfl
  · exact fun _ i ↦ e _ (Ioo_subset_Icc_self i)
  exact (AnalyticOnNhd.eval_polynomial D).mono (subset_univ _)

end Zeros

end Weighted

end
end MandelbrotArea.Periods.RadialSum
