module

public import MandelbrotArea.RadialSumLogInvertedExcess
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
# A closed expression for the second coefficient after the trace gap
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

@[expose] public def correction (n : ℕ) : ℂ :=
  (2:ℂ)^n-(3/2:ℂ)^n + if n = 1 then 1/2 else -1/4*(3/2:ℂ)^(n-2)

variable (M : Motion (n+1))

public theorem trace_deriv :
    coeff M.repelling (n+2) = (n+1:ℂ)*correction (n+1) := by
  have t := after_gap M 1
  have e : coeff (regular M) 1 = deriv (regular M) 0 := by
    have s := Reversion.diff (regular M) 0
    rw [Reversion.zero,Nat.cast_zero,zero_add,one_mul] at s
    exact s.symm
  have d : deriv (regular M) 0 = (((n+1:ℕ):ℂ)*amplitude (n+1) 0 1 + excess M (n+1)) :=
    (differentiable M (n+1)).deriv
  rw [e,d,origin_amplitude,Nat.cast_succ,show 1+(n+1)=n+2 by omega] at t
  rw [t,correction]
  cases n with
  | zero => norm_num [first]
  | succ n =>
    rw [closed,ite_eq_right (by omega : n+1+1 ≠ 1),Nat.cast_succ,
      show n+1+1-2=n by omega]
    ring

public theorem main_coeff :
    coeff (M.reciprocal 1) (n+2) = (n+1:ℂ)*(2*coeff (corePower 2) (n+1)) := by
  have s := M.fixed_coeff (n+1)
  have t := core_power_coeff 2 n
  have q := Nat.choose_succ_right_eq (2+2*(n+1)+n) n
  rw [show 2+2*(n+1)+n-n = 2*(n+2) by omega] at q
  have d : ((2+2*(n+1)+n).choose (n+1):ℂ)*(n+1:ℂ) =
      ((2+2*(n+1)+n).choose n:ℂ)*(2*(n+2:ℂ)) := by exact_mod_cast q
  rw [show n+1+2*(n+1)+1=2+2*(n+1)+n by omega,Nat.cast_succ] at s
  have a : (n+2:ℂ) ≠ 0 := by exact_mod_cast (by omega : n+2 ≠ 0)
  apply mul_left_cancel₀ a
  linear_combination s + (2:ℂ)⁻¹^(n+1)*d - 2*(n+2:ℂ)*t

public theorem combined_coeff (n : ℕ) :
    coeff (Gap.combined n) (n+2) =
      -(n+1:ℂ)*(2*coeff (corePower 2) (n+1)-correction (n+1)) := by
  obtain ⟨N⟩ := has_motion (Nat.succ_pos n)
  have a := combined N (n+2)
  rw [main_coeff,trace_deriv] at a
  linear_combination -a

end Post.Inverted

end LogMean

end
end MandelbrotArea.Periods.RadialSum
