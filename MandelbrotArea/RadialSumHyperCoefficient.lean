module

public import MandelbrotArea.RadialSumHyperModel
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
# The binomial model is exactly a classical hypergeometric function
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Hyper

open Susceptibility Rotation Forward Transfer Deform Band
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

@[expose] public def coefficient (q r : ℕ) :=
  (q:ℝ)/(q+r) * (A q r / Forward.choose q) * D q r

public lemma coefficient_zero (t : 0 < q) : coefficient q 0 = 1 := by
  rw [coefficient,A_zero,div_self (choose_pos _).ne',D_eq]
  simp [div_self (by exact_mod_cast t.ne' : (q:ℝ) ≠ 0)]

public lemma coefficient_pos (t : 0 < q) (r : ℕ) : 0 < coefficient q r := by
  have := D_pos q r
  have := A_pos q r
  have := choose_pos q
  unfold coefficient
  positivity

public lemma D_step (t : 0 < q) (r : ℕ) :
    D q (r+1) * ((r:ℝ)+1) * (q+r) =
      D q r * (q+2*(r:ℝ)) * (q+2*r+1) := by
  have y := adjacent (q+r-1+r) r
  rw [show q+r-1+r+1-r=q+r by omega,show q+r-1+r+1=q+2*r by omega] at y
  rw [D_eq,D_eq,show q+(r+1)-1+(r+1)=q+2*r+1 by omega]
  exact_mod_cast y

@[expose] public def ratio (q r : ℕ) :=
  (((q:ℝ)+2*r)*(q+2*r+1)*(3*q+2*r)*(3*q+2*r+1)) /
    (((q:ℝ)+r)*(q+1+r)*(2*q+1+r)*(r+1))

public theorem coefficient_step (t : 0 < q) (r : ℕ) :
    coefficient q (r+1) = coefficient q r * ratio q r := by
  have h := choose_pos q
  have a : D q (r+1) = D q r * (q+2*(r:ℝ)) * (q+2*r+1) / (((r:ℝ)+1)*(q+r)) := by
    rw [eq_div_iff (by positivity),←mul_assoc,D_step t]
  rw [coefficient,coefficient,A_succ t,a,ratio,Band.ratio,Nat.cast_add_one]
  rw [show (q:ℝ)+(r+1)=q+1+r by ring,show 2*(q:ℝ)+r+1=2*q+1+r by ring]
  field_simp

public theorem number_step (t : 0 < q) (r : ℕ) :
    number q (r+1) = number q r * ((ratio q r:ℂ) / 16) := by
  rw [step t,ratio]
  push_cast
  rw [show (q:ℂ)/2+r = (q+2*r)/2 by ring,
    show (q+1:ℂ)/2+r = (q+2*r+1)/2 by ring,
    show (3*q:ℂ)/2+r=(3*q+2*r)/2 by ring,
    show (3*q+1:ℂ)/2+r=(3*q+2*r+1)/2 by ring]
  ring

public theorem coefficient_eq (t : 0 < q) (r : ℕ) :
    (coefficient q r:ℂ) = number q r * 16^r / number q 0 := by
  induction r with
  | zero => rw [coefficient_zero t,Complex.ofReal_one,pow_zero,mul_one,div_self (zero_ne t)]
  | succ r ih =>
    rw [coefficient_step t,Complex.ofReal_mul,ih,number_step t,pow_succ]
    ring

public theorem representation (t : 0 < q) (z : ℂ) :
    model q z = ∑' r, (coefficient q r:ℂ) * z^r := by
  rw [model,Complex.regularizedHGFun,Complex.regularizedHGFunSeries,
    ← FormalMultilinearSeries.ofScalarsSum,FormalMultilinearSeries.ofScalars_sum_eq,
    ← tsum_div_const]
  refine tsum_congr fun r ↦ ?_
  rw [coefficient_eq t,number,number,smul_eq_mul,mul_pow]
  ring

end TracePair.Hyper

end
end MandelbrotArea.Periods.RadialSum
