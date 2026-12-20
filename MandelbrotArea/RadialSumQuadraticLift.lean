module

public import MandelbrotArea.RadialSumQuadraticExclusion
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A local logarithmic inverse suffices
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

variable {v : Turn} {A : Set ℂ}

/-- A logarithmic inverse with two-sided derivative control. The local germ
relation suffices even when the original multiplier was defined only locally. -/
@[expose] public def Lift (v : Turn) (R : ℂ → ℂ) (r : ℝ) :=
  ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 r) ∧
    (R ∘ Complex.exp =ᶠ[𝓝 0] fun z ↦ v.val*Complex.exp (g z)) ∧
    ∀ z ∈ ball (0:ℂ) r, ratio v/2 ≤ ‖deriv g z‖ ∧ ‖deriv g z‖ ≤ 2*ratio v

public theorem lift_band (h : Contact U V v.val (orderOf v.val) R)
    (p : 0 < r) (t : Lift v R r) : SpeedBand v R r 2 := by
  obtain ⟨g,a,b,e⟩ := t
  refine ⟨deriv g,fun z y ↦ (a z y).deriv,?_,e⟩
  have u : Tendsto Complex.exp (𝓝 0) (𝓝 1) := by
    simpa only [Complex.exp_zero] using (Complex.continuous_exp.tendsto 0)
  filter_upwards [b,b.deriv,ball_mem_nhds (0:ℂ) p,
    u.eventually h.regular.eventually_analyticAt] with z j k y s
  have t := (a z y).differentiableAt.hasDerivAt
  have d := s.differentiableAt.hasDerivAt.comp z (Complex.hasDerivAt_exp z)
  rw [d.deriv,(t.cexp.const_mul v.val).deriv] at k
  unfold speed
  rw [k,show R (Complex.exp z) = _ from j,← mul_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero (parent_nonzero h) (Complex.exp_ne_zero _))]

/-- The excluded parameters are a set, so the analytic and geometric
requirements can be used independently of a formalization of external rays. -/
@[expose] public def ChartOn (U : ↑components) (A S : Set ℂ) :=
  ∃ g : ℂ → ℂ, EqOn g (extended U) (ball 0 1) ∧
    AnalyticOnNhd ℂ g S ∧ InjOn g S ∧ MapsTo g S Aᶜ

public lemma ChartOn.restrict {S T : Set ℂ} (a : ChartOn U A S) (b : T ⊆ S) :
    ChartOn U A T := by
  obtain ⟨g,u,v,w,t⟩ := a
  exact ⟨g,u,v.mono b,w.mono b,t.mono_left b⟩

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
