module

public import MandelbrotArea.RadialSumLogPostBoundary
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
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Reverting the product of the multiplier and a parameter power
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Post

/-- A specified analytic inverse at zero of the map z ↦ z f(z). -/
public structure Inverse (f g : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ g 0
  zero : g 0 = 0
  left : ∀ᶠ z in 𝓝 0, g (z*f z) = z
  right : ∀ᶠ t in 𝓝 0, g t * f (g t) = t

public theorem exists_inverse (a : AnalyticAt ℂ f 0) (b : f 0 ≠ 0) :
    ∃ g : ℂ → ℂ, Inverse f g := by
  let F := fun z ↦ z*f z
  have u : AnalyticAt ℂ F 0 := analyticAt_id.fun_mul a
  have e : F 0 = 0 := zero_mul _
  have d : deriv F 0 ≠ 0 := by
    unfold F
    rw [((hasDerivAt_id' 0).fun_mul a.differentiableAt.hasDerivAt).deriv,one_mul,zero_mul,add_zero]
    exact b
  let g := u.hasStrictDerivAt.localInverse _ _ _ d
  have l : ∀ᶠ z in 𝓝 0, g (F z) = z := u.hasStrictDerivAt.eventually_left_inverse d
  have r : ∀ᶠ t in 𝓝 (F 0), F (g t) = t := u.hasStrictDerivAt.eventually_right_inverse d
  have h : g (F 0) = 0 := l.self_of_nhds
  have k : AnalyticAt ℂ g (F 0) := u.analyticAt_localInverse d
  rw [e] at r h k
  exact ⟨g,k,h,l,r⟩

open scoped Classical in
@[expose] public def inverse (f : ℂ → ℂ) : ℂ → ℂ :=
  if a : AnalyticAt ℂ f 0 ∧ f 0 ≠ 0 then (exists_inverse a.1 a.2).choose else fun _ ↦ 0

public theorem inverse_spec (a : AnalyticAt ℂ f 0) (b : f 0 ≠ 0) : Inverse f (inverse f) := by
  rw [inverse,dite_eq_left ⟨a,b⟩]
  exact (exists_inverse a b).choose_spec

@[expose] public def density (U : ↑components) (w : ℂ) := extended U w ^ period U
@[expose] public def branch (U : ↑components) := inverse (density U)
@[expose] public def deformed (U : ↑components) (t : ℂ) := extended U (branch U t)

public lemma density_analytic (U : ↑components) : AnalyticAt ℂ (density U) 0 :=
  (analyticChart U (by simp : ‖(0:ℂ)‖ < 1)).fun_pow _

public lemma density_nonzero (d : 1 < period U) : density U 0 ≠ 0 :=
  pow_ne_zero _ (chart_ne d (by simp : ‖(0:ℂ)‖ < 1))

public theorem branch_spec (d : 1 < period U) : Inverse (density U) (branch U) :=
  inverse_spec (density_analytic U) (density_nonzero d)

public theorem deformed_analytic (d : 1 < period U) : AnalyticAt ℂ (deformed U) 0 :=
  (analyticChart U (by simp : ‖(0:ℂ)‖ < 1)).comp_of_eq
    (branch_spec d).analytic (branch_spec d).zero

public theorem law (d : 1 < period U) :
    ∀ᶠ t in 𝓝 0, branch U t * deformed U t ^ period U = t := (branch_spec d).right

public theorem substitution (d : 1 < period U) :
    ∀ᶠ w in 𝓝 0, deformed U (w*density U w) = extended U w := by
  filter_upwards [(branch_spec d).left] with w h
  rw [deformed,h]

public lemma deformed_zero (d : 1 < period U) : deformed U 0 = extended U 0 := by
  rw [deformed,(branch_spec d).zero]

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
