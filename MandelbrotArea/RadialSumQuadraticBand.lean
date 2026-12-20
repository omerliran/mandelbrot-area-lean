module

public import MandelbrotArea.RadialSumQuadraticSpeed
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
import Mathlib.NumberTheory.LSeries.RiemannZeta

import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# From distortion in a logarithmic disk to a complex contact bound
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn}

/-- Only the germ needs to agree with the continued parent. -/
@[expose] public def SpeedBand (v : Turn) (R : ℂ → ℂ) (r B : ℝ) :=
  ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball 0 r) ∧ f =ᶠ[𝓝 0] speed R ∧
    ∀ z ∈ ball (0:ℂ) r, ratio v/B ≤ ‖f z‖ ∧ ‖f z‖ ≤ B*ratio v

public lemma local_band (h : Contact U V v.val (orderOf v.val) R) (d : 1 < B) :
    ∃ r > 0, SpeedBand v R r B := by
  have a := speed_analytic h
  have m : ‖speed R 0‖ = ratio v := by
    rw [speed_start h,norm_neg,Complex.norm_real,Real.norm_of_nonneg (ratio_positive v).le]
  have t := ratio_positive v
  have l : ratio v/B < ‖speed R 0‖ := by
    rw [m,div_lt_iff₀ (one_pos.trans d)]
    exact lt_mul_of_one_lt_right t d
  have u : ‖speed R 0‖ < B*ratio v := m.trans_lt (lt_mul_of_one_lt_left t d)
  obtain ⟨r,p,b⟩ := Metric.eventually_nhds_iff_ball.mp
    (a.eventually_analyticAt.and (a.continuousAt.norm.eventually (Ioo_mem_nhds l u)))
  exact ⟨r,p,speed R,fun z e ↦ (b z e).1,EventuallyEq.rfl,
    fun z e ↦ ⟨(b z e).2.1.le,(b z e).2.2.le⟩⟩

public theorem band_bound (h : Contact U V v.val (orderOf v.val) R)
    (p : 0 < r) (d : 1 < B) (m : SpeedBand v R r B) :
    π * r * ‖remainder v R 1‖ ≤ 4*Real.log B := by
  obtain ⟨f,a,b,e⟩ := m
  have t := ratio_positive v
  have u : ‖f 0‖ = ratio v := by
    rw [b.eq_of_nhds,speed_start h,norm_neg,Complex.norm_real,Real.norm_of_nonneg t.le]
  have y := annulus p d t a u e
  rw [b.deriv_eq,speed_slope h,norm_mul,norm_neg,Complex.norm_real,
    Real.norm_of_nonneg t.le] at y
  apply le_of_mul_le_mul_right _ t
  linarith only [y]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
