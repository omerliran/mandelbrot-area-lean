module

public import MandelbrotArea.RadialSumDeformArea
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
# The response at a primitive prime order and its exponentially small exceptional periods
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Deform

open Susceptibility
open Lauricella (K)
open Rotation

variable {v : ℂ}

public lemma prime_multiplier (t : q.Prime) (h : IsPrimitiveRoot v q) (p : ℕ) :
    multiplier p v = if q ∣ p then 1 else -1/(q:ℂ)^2 := by
  by_cases e : q ∣ p
  · rw [multiplier,(h.pow_eq_one_iff_dvd p).mpr e,orderOf_one,select_one,ite_eq_left e]
  have b := t.coprime_iff_not_dvd.mpr e
  rw [multiplier,← (h.pow_of_coprime p b.symm).eq_orderOf,selector,Rotation.unitary,
    ite_eq_left b,LogMean.mu,ArithmeticFunction.moebius_apply_prime t,ite_eq_right e]
  push_cast
  rfl

public lemma mass_zero (p : ℕ) : mass p 0 = 0 := by simp [mass,centerTerm]

public lemma period_decay (h : ‖z‖ ≤ 1) (p : ℕ) : ‖periodValue p z‖ ≤ area p * ‖z‖^p := by
  refine (entry_sum p h).norm_le_of_bounded ((mass_sum p).mul_right _) fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl|t
  · simp [entry,mass_zero]
  rw [entry,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (mass_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg z) h (Nat.le_mul_of_pos_right _ t)) (mass_nonneg _ _)

public theorem prime_error (t : q.Prime) (u : IsPrimitiveRoot v q) (h : ‖z‖ ≤ 1) :
    ‖(q:ℂ)^2 * amplitude v z + total z‖ ≤
      volume.real Periods.attracting * (((q:ℝ)^2+1)*‖z‖^q) := by
  have l := ((amplitude_sum v h).mul_left ((q:ℂ)^2)).add (total_sum h)
  have b : HasSum area (volume.real Periods.attracting) := by
    apply Complex.hasSum_ofReal.mp
    exact Moving.attracting_integral.congr_fun fun p ↦ (Moving.integral_eq p).symm
  refine l.norm_le_of_bounded (b.mul_right _) fun p ↦ ?_
  rw [prime_multiplier t u]
  by_cases e : q ∣ p
  · rw [ite_eq_left e,one_mul,← add_one_mul,norm_mul,← Complex.ofReal_natCast,
      ← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),mul_left_comm (area p)]
    rcases Nat.eq_zero_or_pos p with rfl|w
    · rw [period_zero,norm_zero,mul_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (area_nonneg _) (by positivity))
    exact mul_le_mul_of_nonneg_left ((period_decay h p).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) h
        (Nat.le_of_dvd w e)) (area_nonneg p))) (by positivity)
  have y : (q:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast t.ne_zero)
  rw [ite_eq_right e,← mul_assoc,mul_div_cancel₀ _ y,neg_one_mul,neg_add_cancel,norm_zero]
  exact mul_nonneg (area_nonneg _) (by positivity)

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
