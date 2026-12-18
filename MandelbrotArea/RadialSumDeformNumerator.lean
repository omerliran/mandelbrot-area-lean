module

public import MandelbrotArea.RadialSumDeformExcess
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
# The numerator at the pole of the complete critical trace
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

open LogMean.Post.Laurent (First)
open Offset (Limited cleared rowSeries)
local notation "cf" => PowerSeries.coeff

public lemma cleared_first : cleared 1 = PowerSeries.X^2 := by
  apply PowerSeries.ext
  intro n
  rw [← Offset.num_eq,PowerSeries.coeff_X_pow]
  by_cases h : 2 < n
  · rw [Offset.num_zero (by omega),Rat.cast_zero,ite_eq_right (by omega)]
  interval_cases n <;> norm_num [Offset.num,Offset.series,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    Offset.zero_one,Offset.one_one]

public lemma first_series : rowSeries 1 = PowerSeries.X^2 := by
  have b := Offset.cleared_succ 0
  simpa only [cleared_first,zero_add,Nat.cast_one,one_mul,pow_zero,mul_one,
    Finset.sum_range_one,Offset.scaled_zero,zero_mul,sub_zero] using b.symm

@[expose] public def partNumerator (m : ℕ) :=
  ((m+2:ℕ):First)*rowSeries (m+2)*(1-PowerSeries.X)^m -
    ∑ i ∈ Finset.range (m+1), Offset.scaled i * rowSeries (m+2-i) * (1-PowerSeries.X)^m

public lemma part_limit (m : ℕ) : Limited (2*m+3) (partNumerator m) := by
  apply Limited.sub
  · exact (((Limited.row _).scale _).mul (Limited.pow _)).mono (by omega)
  apply Limited.sum
  intro i e
  have h := Finset.mem_range.mp e
  rw [show Offset.scaled i * rowSeries (m+2-i) * (1-PowerSeries.X)^m =
      cleared i * rowSeries (m+2-i) * (1-PowerSeries.X)^(m-i) by
        unfold cleared
        rw [show (1-PowerSeries.X:First)^m=(1-PowerSeries.X)^i*(1-PowerSeries.X)^(m-i) by
          rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ h)]]
        ring]
  exact (((Offset.degree _).mul (Limited.row _)).mul (Limited.pow _)).mono (by omega)

public theorem step (m : ℕ) :
    cleared (m+2) = partNumerator m * (1-PowerSeries.X) - cleared (m+1) * PowerSeries.X^2 := by
  rw [Offset.cleared_succ,Finset.sum_range_succ,show m+1+1-(m+1)=1 by omega,
    first_series,partNumerator,sub_mul,Finset.sum_mul,cleared,pow_succ]
  have e : ∀ i, Offset.scaled i * rowSeries (m+1+1-i) * ((1-PowerSeries.X)^m * (1-PowerSeries.X))
      = Offset.scaled i * rowSeries (m+2-i) * (1-PowerSeries.X)^m * (1-PowerSeries.X) :=
    fun _ ↦ (mul_assoc _ _ _).symm
  simp_rw [e]
  ring

public lemma x_sum (P : First) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), cf i (P * PowerSeries.X)) = ∑ i ∈ Finset.range n, cf i P := by
  rw [Finset.sum_range_succ',PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,
    PowerSeries.constantCoeff_X,mul_zero,add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ PowerSeries.coeff_succ_mul_X _ _

public lemma telescope (P : First) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), cf i (P * (1-PowerSeries.X)) = cf n P := by
  simp only [mul_sub,mul_one,map_sub,Finset.sum_sub_distrib,x_sum]
  rw [Finset.sum_range_succ,add_sub_cancel_left]

public theorem numerator (m : ℕ) :
    ∑ i ∈ Finset.range (2*(m+1)+1), cf i (cleared (m+1)) = (-1:ℂ)^m := by
  induction m with
  | zero =>
    simp only [zero_add,cleared_first,PowerSeries.coeff_X_pow,pow_zero,Finset.sum_ite_eq',
      Finset.mem_range,ite_eq_left (by decide : 2 < 2*1+1)]
  | succ m ih =>
    rw [show m.succ+1=m+2 from rfl,step]
    simp only [map_sub,Finset.sum_sub_distrib]
    rw [telescope,part_limit m _ (by omega),zero_sub,pow_succ (-1:ℂ) m,show (2*(m+2)+1) =
      (2*(m+1)+1)+1+1 by omega,pow_succ PowerSeries.X 1,pow_one,← mul_assoc,x_sum,x_sum,ih,mul_neg_one]

public theorem numerator_rat (m : ℕ) :
    ∑ i ∈ Finset.range (2*(m+1)+1), Offset.num (m+1) i = (-1:ℚ)^m := by
  apply (Rat.castHom ℂ).injective
  change ((↑(∑ i ∈ Finset.range (2*(m+1)+1), Offset.num (m+1) i)):ℂ) = ((↑((-1:ℚ)^m)):ℂ)
  simp only [Rat.cast_sum,Offset.num_eq,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,numerator]

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
