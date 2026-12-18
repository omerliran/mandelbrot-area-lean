module

public import MandelbrotArea.RadialSumLogInvertedJet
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
# Separating the first variation from dilation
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

namespace Post.Inverted

open Gap

variable (M : Motion n)

public lemma piece (h : i ≤ j) :
    HasDerivAt (fun c ↦ amplitude i c (ratioAt M c)*jet c (ratioAt M c) (j-i))
      ((j:ℂ)*(amplitude i 0 1 * jet 0 1 (j-i)) +
        (excess M i * jet 0 1 (j-i) + amplitude i 0 1 * extra (j-i))) 0 := by
  have t := (differentiable M i).mul (jet_deriv M (j-i))
  rw [ratio_zero,Nat.cast_sub h] at t
  convert t using 1
  ring

public lemma excess_rec (j : ℕ) :
    excess M j = (j:ℂ)*extra j -
      ∑ i ∈ Finset.range j, (excess M i * jet 0 1 (j-i)+amplitude i 0 1*extra (j-i)) := by
  have u := ((jet_deriv M j).const_mul (j:ℂ)).sub
    (HasDerivAt.fun_sum (u:=Finset.range j) (fun i d ↦ piece M (Finset.mem_range.mp d).le))
  have e := u.congr_of_eventuallyEq (f₁:=fun c ↦ amplitude j c (ratioAt M c))
    (Eventually.of_forall fun c ↦ amplitude_rec c (ratioAt M c) j)
  have t := (differentiable M j).unique e
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at t
  have b := amplitude_rec 0 1 j
  linear_combination t-(j:ℂ)*b

public lemma base : excess M 0 = 0 := by
  rw [excess_rec]
  simp

public lemma amplitude_zero : amplitude 0 0 1 = 0 := by rw [amplitude_rec]; simp

public lemma sum_extra (j : ℕ) :
    ∑ i ∈ Finset.range (j+1), amplitude i 0 1 * extra (j+1-i) = amplitude j 0 1 / 2 := by
  rw [Finset.sum_range_succ,Finset.sum_eq_zero (fun i d ↦ show
      amplitude i 0 1 * extra (j+1-i) = 0 by
        have u := Finset.mem_range.mp d
        rw [extra,ite_eq_right (by omega),mul_zero]),zero_add,extra,ite_eq_left (by omega)]
  ring

public lemma shifted (j : ℕ) :
    excess M (j+1) = (j+1:ℂ)*extra (j+1) -
      ∑ i ∈ Finset.range (j+1), excess M i * jet 0 1 (j+1-i) - amplitude j 0 1/2 := by
  rw [excess_rec,Finset.sum_add_distrib,sum_extra,Nat.cast_succ]
  ring

public lemma first : excess M 1 = 1/2 := by
  rw [shifted]
  simp [amplitude_zero,extra,base]

public lemma double_sum (j : ℕ) :
    ∑ i ∈ Finset.range (j+2), excess M i * jet 0 1 (j+2-i) =
      2*(∑ i ∈ Finset.range (j+1), excess M i * jet 0 1 (j+1-i)) + excess M (j+1)/2 := by
  rw [Finset.sum_range_succ,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i e ↦ ?_
    have t := Finset.mem_range.mp e
    rw [show j+2-i=j-i+1+1 by omega,show j+1-i=j-i+1 by omega,
      origin_step,mul_left_comm]
  rw [show j+2-(j+1)=1 by omega]
  norm_num [jet,factor,pos]
  ring

public lemma second : excess M 2 = -(1/2) := by
  rw [shifted, double_sum M 0, origin_amplitude,first]
  norm_num [extra,base]

public lemma step (j : ℕ) :
    excess M (j+2+1) = 3/2 * excess M (j+2) - 1/4 * (3/2:ℂ)^(j+1) := by
  have e := shifted M (j+2)
  rw [show j+2+1=j+1+2 by omega,double_sum,show j+1+1=j+2 by omega] at e
  have d := shifted M (j+1)
  rw [show j+1+1=j+2 by omega] at d
  simp only [extra,ite_eq_right (by omega : j+1+2 ≠ 1),ite_eq_right (by omega : j+2 ≠ 1),
    mul_zero,origin_amplitude,pow_succ] at d e ⊢
  linear_combination e - 2*d

public theorem closed (j : ℕ) :
    excess M (j+2) = -(j+2:ℂ)/4 * (3/2:ℂ)^j := by
  induction j with
  | zero => norm_num [second]
  | succ j ih =>
    rw [Nat.cast_succ,show j+1+2=j+2+1 by omega,step,ih,pow_succ]
    ring

end Post.Inverted

end LogMean

end
end MandelbrotArea.Periods.RadialSum
