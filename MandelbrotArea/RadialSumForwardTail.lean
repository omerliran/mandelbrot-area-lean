module

public import MandelbrotArea.RadialSumForwardRemainder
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
# Absolute bounds on the inner Cauchy coefficients away from the principal pair
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Forward

open Susceptibility
open Lauricella (K)

open Rotation Deform

@[expose] public def residual (q d k : ℕ) : ℂ :=
  if 1 < d*k then
    (scaleAt q)^(q*d*k) * k * combined (q-1) (q*d) k else 0

@[expose] public def price (q : ℕ) : ℝ := (20*(q:ℝ))*6^q

public lemma price_pos (q : ℕ) : 0 ≤ price q := by unfold price; positivity

public lemma tiny (t : q.Prime) (e : 0 < d) (v : 0 < k) :
    ‖scaleAt q^(q*d*k)‖ * k * 2^d ≤ (1/4:ℝ)^k := by
  have b : (2:ℝ) ≤ q := by exact_mod_cast t.two_le
  have c : ((q:ℝ)⁻¹)^4 ≤ (1/16:ℝ) := by
    have h := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) b) 4
    exact h.trans (by norm_num)
  have a : (k:ℝ) ≤ 2^(d*k) := by
    exact_mod_cast ((Nat.lt_two_pow_self (n:=k)).le.trans (Nat.pow_le_pow_right
      (by decide : 0 < 2) (Nat.le_mul_of_pos_left _ e)))
  rw [norm_pow,mul_assoc q d k,pow_mul,scale_decay t.pos]
  refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) c _) a
    (Nat.cast_nonneg _) (by positivity)) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_mul_of_pos_right _ v)) (by positivity) (by positivity)).trans ?_
  rw [←mul_pow,←mul_pow,show (1/16:ℝ)*2*2=1/4 by norm_num]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left _ e)

public theorem residual_bound (t : q.Prime) (e : 0 < d) (k : ℕ) :
    ‖residual q d k‖ ≤ (1/4:ℝ)^k * price q := by
  unfold residual
  split
  next h =>
    have v : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < d*k)
    rw [norm_mul,norm_mul,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (remainder_bound t e v h) (by positivity)).trans ?_
    rw [mul_assoc ((2:ℝ)^d),←mul_assoc,price]
    exact mul_le_mul_of_nonneg_right (tiny t e v) (by positivity)
  rw [norm_zero]
  exact mul_nonneg (by positivity) (price_pos _)

@[expose] public def residue (q d : ℕ) := ∑' k, residual q d k

public theorem residue_bound (t : q.Prime) (e : 0 < d) :
    ‖residue q d‖ ≤ 2 * price q := by
  have b := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_right (price q)
  have y := Summable.of_norm_bounded b.summable (residual_bound t e)
  refine (norm_tsum_le_tsum_norm y.norm).trans
    ((y.norm.tsum_le_tsum (residual_bound t e) b.summable).trans ?_)
  rw [b.tsum_eq]
  exact mul_le_mul_of_nonneg_right (by norm_num) (price_pos _)

public theorem residual_sum (t : q.Prime) (e : 0 < d) :
    HasSum (residual q d) (residue q d) := by
  have b := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_right (price q)
  exact (Summable.of_norm_bounded b.summable (residual_bound t e)).hasSum

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
