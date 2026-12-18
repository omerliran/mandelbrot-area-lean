module

public import MandelbrotArea.RadialSumLogCommonFiltered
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
# Exact inverse-power sums over periods dividing a prescribed return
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

namespace Common

open Gap

@[expose] public def value (j : ℕ) (U : ↑components) (z : ℂ) :=
  (extended U z)⁻¹^(j+1)

public lemma deriv_eq (j : ℕ) (u : 1 < period U) :
    deriv (value j U) =ᶠ[𝓝 0] fun w ↦
      (-(j+1:ℂ) * (-1:ℂ)^j) * Test.rate (Gap.test j) U w := by
  have h := analyticChart U (by simp : ‖(0:ℂ)‖ < 1)
  filter_upwards [h.eventually_analyticAt,h.continuousAt.eventually_ne (Post.origin_ne u)] with w a b
  unfold value
  rw [((a.differentiableAt.hasDerivAt.fun_inv b).fun_pow _).deriv,Test.rate,
    Gap.test,pole,zero_sub,inv_neg,neg_eq_neg_one_mul ((extended U w)⁻¹),mul_pow,pow_add]
  rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_add]
  have y : ((-1:ℂ)^j)^2 = 1 := by
    rw [← pow_mul,mul_comm j,pow_mul,neg_one_sq,one_pow]
  field_simp
  rw [y,one_div,pow_succ _ (j+1),pow_succ _ j]
  field_simp

public lemma entry_eq (j k : ℕ) (u : 1 < period U) :
    coeff (value j U) (k+1) = (-(j+1:ℂ) * (-1:ℂ)^j) * Test.entry (Gap.test j) U k := by
  have h := analyticChart U (by simp : ‖(0:ℂ)‖ < 1)
  have a : AnalyticAt ℂ (Test.rate (Gap.test j) U) 0 :=
    (((pole_analytic (Post.origin_ne u).symm).comp h).fun_pow _).fun_mul h.deriv
  have y := Reversion.diff (value j U) k
  rw [coeff_congr (deriv_eq j u),Reversion.scale a] at y
  rw [Test.entry,← mul_div_assoc,eq_div_iff (Post.Inverted.number k),mul_comm]
  exact y.symm

@[expose] public def row (j p k : ℕ) :=
  ∑ U ∈ Collar.block p, coeff (value j U) k

public lemma row_eq (e : 1 < p) (h : p ∣ m) (v : 0 < m) (j : ℕ) :
    row j p (m/p) =
      (-(j+1:ℂ) * (-1:ℂ)^j) * ∑ U ∈ Collar.block p, Test.channel (Gap.test j) m U := by
  rw [row,Finset.mul_sum]
  refine Finset.sum_congr rfl fun U t ↦ ?_
  have a := Collar.mem_block.mp t
  have s := Nat.div_pos (Nat.le_of_dvd v h) (show 0 < p by omega)
  rw [Test.channel,a,← entry_eq j _ (show 1 < period U by omega),Nat.sub_add_cancel s]

public theorem powers (h : n ∣ m) (z : 0 < m) (t : j+1 < n) :
    ∑ p ∈ n.divisors.erase 1, row j p (m/p) =
      -(2:ℂ)⁻¹^m * ((m+2*j+1).choose j:ℂ) := by
  have f (p : ℕ) (a : p ∈ n.divisors.erase 1) :
      row j p (m/p) =
        (-(j+1:ℂ) * (-1:ℂ)^j) * ∑ U ∈ Collar.block p, Test.channel (Gap.test j) m U := by
    obtain ⟨u,b⟩ := Finset.mem_erase.mp a
    have l := divisor_pos b
    exact row_eq (by omega) ((Nat.dvd_of_mem_divisors b).trans h) z j
  have s : ((-1:ℂ)^j)^2 = 1 := by
    rw [← pow_mul,mul_comm j,pow_mul,neg_one_sq,one_pow]
  rw [Finset.sum_congr rfl f,← Finset.mul_sum,filtered_channels h z t]
  have v := Post.Inverted.number j
  field_simp
  linear_combination -((m+2*j+1).choose j:ℂ) * s

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
