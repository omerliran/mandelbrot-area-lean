module

public import MandelbrotArea.RadialSumBandScale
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
# Isolating the dominant short trace in the prime row
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Band

open Susceptibility Rotation Forward Transfer Deform
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

public lemma first_channel (t : Window q r) :
    Forward.channel (q+r-1) q 1 1 = -(fixed q r:ℂ) := by
  simp [Forward.channel,mu,ArithmeticFunction.moebius_apply_prime t.prime,Rotation.short,
    Common.aggregate,fixedTerm,fixed,A]

public lemma last_channel (t : Window q r) :
    Forward.channel (q+r-1) q 1 q = ((main q r - value q r 1:ℝ):ℂ) := by
  rw [Forward.channel,Nat.div_self t.pos,mul_one,main_short t]
  simp [mu]

public theorem pair (t : Window q r) :
    Rotation.combined (q+r-1) q 1 =
      (((main q r-value q r 1)^2 - 2*(main q r-value q r 1)*fixed q r:ℝ):ℂ) := by
  have a := t.pos
  have b := t.less
  have y := off_diagonal (j:=q+r-1) t.prime (by omega) one_pos one_pos t.prime.ne_one.symm
  simp only [mul_one,Forward.link,ite_eq_left (dvd_mul_right q q),one_mul,ite_eq_left (dvd_refl q),
    first_channel t,last_channel t,map_neg,Complex.conj_ofReal] at y
  rw [y]
  push_cast
  ring

public lemma main_mul (q r : ℕ) : main q r * fixed q r = D q r * A q r := by
  rw [main,fixed,mul_mul_mul_comm,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)),one_mul]

public lemma fixed_nonneg (q r : ℕ) : 0 ≤ fixed q r := by
  have := A_pos q r
  unfold fixed
  positivity

public theorem pair_error (t : Window q r) :
    ‖Rotation.combined (q+r-1) q 1 + 2*(D q r:ℂ)*A q r‖ ≤ 3 * expense q r := by
  have y : 0 ≤ 2*value q r 1*fixed q r :=
    mul_nonneg (mul_nonneg (by norm_num) (value_nonneg _ _ _)) (fixed_nonneg _ _)
  have e := ((pow_le_pow_left₀ (first_bounds t).1 (first_bounds t).2 2).trans (main_square q r))
  have l : value q r 1*fixed q r ≤ expense q r := by
    rw [mul_comm,←expense_eq]
    exact mul_le_mul (fixed_bound _ _) (value_one t) (value_nonneg _ _ _) (by positivity)
  rw [pair t,show (2:ℂ)*(D q r:ℂ)*A q r = ((2*D q r*A q r:ℝ):ℂ) by push_cast;rfl,
    ←Complex.ofReal_add,mul_assoc 2 (D q r),← main_mul,
    show (main q r-value q r 1)^2-2*(main q r-value q r 1)*fixed q r+
      2*(main q r*fixed q r)=(main q r-value q r 1)^2+2*value q r 1*fixed q r by ring,
    Complex.norm_real,Real.norm_of_nonneg (add_nonneg (sq_nonneg _) y)]
  linarith only [l,e]

end TracePair.Band

end
end MandelbrotArea.Periods.RadialSum
