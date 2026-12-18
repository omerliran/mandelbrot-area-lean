module

public import MandelbrotArea.RadialSumOffsetBranch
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
# Rationality under Euler differentiation in the Catalan parameter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Offset

open Susceptibility
open LogMean.Post.Laurent (First Double)
open LogMean.Post
open Project (channel allPairs)

open Polynomial
open Laurent (RationalOn Q)

public lemma transfer (h : RationalOn domain f) (t : ∀ z ∈ domain, f z = g z) :
    RationalOn domain g := by
  obtain ⟨A,D,e⟩ := h
  exact ⟨A,D,fun z b ↦ ⟨(e z b).1,(t z b).symm.trans (e z b).2⟩⟩

public lemma rational_derivative (h : RationalOn domain f) :
    RationalOn domain (deriv f) := by
  obtain ⟨A,D,e⟩ := h
  refine ⟨derivative A * D - A * derivative D,D^2,fun z b ↦ ?_⟩
  obtain ⟨d,_⟩ := e z b
  rw [map_pow,map_sub,map_mul,map_mul]
  refine ⟨pow_ne_zero _ d,?_⟩
  have t : f =ᶠ[𝓝 z] (fun w : ℂ ↦ aeval w A) / (fun w : ℂ ↦ aeval w D) := by
    filter_upwards [domain_open.eventually_mem b] with w p using (e w p).2
  exact (t.deriv_eq).trans ((A.hasDerivAt_aeval z).div (D.hasDerivAt_aeval z) d).deriv

public lemma rational_const (q : ℚ) : RationalOn domain (fun _ ↦ (q:ℂ)) :=
  RationalOn.const (Laurent.q_iff.mpr ⟨q,rfl⟩)

public lemma rational_first : RationalOn domain (fun z ↦ 1-z) :=
  (RationalOn.const Q.one_mem).sub RationalOn.input

public lemma rational_second : RationalOn domain (fun z ↦ 1-2*z) :=
  (RationalOn.const Q.one_mem).sub ((RationalOn.const Laurent.q_two).mul RationalOn.input)

public lemma rational_arg : RationalOn domain arg := RationalOn.input.mul rational_first

public lemma arg_deriv (z : ℂ) : HasDerivAt arg (1-2*z) z := by
  convert (hasDerivAt_id' z).fun_mul ((hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id' z)) using 1
  · rfl
  simp
  ring

public lemma euler_rational (h : AnalyticOnNhd ℂ f disc)
    (t : RationalOn domain (fun u ↦ f (arg u))) :
    RationalOn domain (fun u ↦ arg u * deriv f (arg u)) := by
  refine transfer ((rational_arg.mul (rational_derivative t)).div rational_second
    (fun _ b ↦ second_ne b.2.1)) (fun z b ↦ ?_)
  have e : deriv (fun u ↦ f (arg u)) z = deriv f (arg z) * (1-2*z) :=
    ((h _ b.1).differentiableAt.hasDerivAt.comp z (arg_deriv z)).deriv
  rw [e,← mul_assoc,mul_div_cancel_right₀ _ (second_ne b.2.1)]

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
