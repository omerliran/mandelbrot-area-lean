module

public import MandelbrotArea.RadialSumBandCoefficients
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
# A common majorant for the polar square and the transfer error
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

public lemma binomial_bound (q r : ℕ) :
    D q r * 2^(q+r) ≤ (3:ℝ)^(q+2*r) := by
  have y : D q r ≤ ((q+2*r).choose r:ℝ) := by
    rw [D_eq]
    exact Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
  have a := Finset.single_le_sum (s:=Finset.range (q+2*r+1))
    (f:=fun i ↦ (1:ℝ)^i * 2^(q+2*r-i) * ((q+2*r).choose i:ℝ))
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega : r<q+2*r+1))
  rw [←add_pow,one_pow,one_mul,show q+2*r-r=q+r by omega,show (1:ℝ)+2=3 by norm_num,mul_comm] at a
  exact (mul_le_mul_of_nonneg_right y (by positivity)).trans a

public lemma binomial_minor (q r : ℕ) :
    D q r ≤ (3/2:ℝ)^q * 8^r := by
  have e := binomial_bound q r
  rw [pow_add,pow_add,pow_mul] at e
  rw [←le_div_iff₀ (by positivity)] at e
  refine e.trans ?_
  rw [div_pow,show (3:ℝ)^q * (3^2)^r / (2^q*2^r) = (3^q/2^q)*((3^2/2)^r) by rw [div_pow]; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (by positivity)

@[expose] public def expense (q r : ℕ) : ℝ := 6^q * 8^r * D q r

public lemma expense_pos (q r : ℕ) : 0 < expense q r := by
  have := D_pos q r
  unfold expense
  positivity

public lemma main_square (q r : ℕ) : main q r ^ 2 ≤ expense q r := by
  rw [main,expense,mul_pow,sq (D q r),←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (D_pos _ _).le
  refine (mul_le_mul_of_nonneg_left (binomial_minor q r) (by positivity :
    0 ≤ ((2:ℝ)^q)^2)).trans_eq ?_
  rw [pow_right_comm (2:ℝ),←mul_assoc,←mul_pow]
  norm_num

public lemma expense_eq (q r : ℕ) : (4:ℝ)^(q+r) * loss q r = expense q r := by
  rw [expense,loss,show (6:ℝ)=4*(3/2) by norm_num,show (8:ℝ)=4*2 by norm_num,
    pow_add,mul_pow,mul_pow]
  ring

@[expose] public def fixed (q r : ℕ) := (2:ℝ)⁻¹^q * A q r

public lemma fixed_bound (q r : ℕ) : fixed q r ≤ 4^(q+r) := by
  have l := A_pos q r
  have y : A q r ≤ 2^(q+2*(q+r-1)+1) := by
    unfold A
    exact_mod_cast Nat.choose_le_two_pow _ _
  rcases Nat.eq_zero_or_pos (q+r) with h|h
  · simp [fixed,A,show q=0 by omega,show r=0 by omega]
  rw [fixed,inv_pow,inv_mul_le_iff₀ (by positivity)]
  refine y.trans ?_
  rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end TracePair.Band

end
end MandelbrotArea.Periods.RadialSum
