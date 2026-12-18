module

public import MandelbrotArea.RadialSumForwardPolar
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
# Exact first inverse pair at the scale of a binomial coefficient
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

open LogMean Rotation Deform

@[expose] public def choose (q : ℕ) : ℝ :=
  ((q+2*(q-1)+1).choose (q-1):ℝ)

public lemma choose_pos (q : ℕ) : 0 < choose q := by
  unfold choose
  exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))

public lemma first_channel (t : q.Prime) :
    channel (q-1) q 1 1 = - ((2:ℂ)⁻¹^q * choose q) := by
  simp [channel,mu,ArithmeticFunction.moebius_apply_prime t,Rotation.short,
    Common.aggregate,fixedTerm,choose]

public lemma last_channel (t : q.Prime) :
    channel (q-1) q 1 q = (radicalValue q 1:ℂ) := by
  have v := wall_channel (d:=1) (k:=1) t.pos (by decide)
  simpa [mu] using v

public theorem pair (t : q.Prime) :
    combined (q-1) q 1 =
      ((radicalValue q 1^2 - 2 * (1-(3/4:ℝ)^q) * choose q:ℝ):ℂ) := by
  have y := off_diagonal (j:=q-1) t (by have := t.pos; omega) one_pos one_pos t.ne_one.symm
  simp only [mul_one,link,ite_eq_left (dvd_mul_right q q),one_mul,ite_eq_left (dvd_refl q),
    first_channel t,last_channel t,map_neg,map_mul,map_pow,map_inv₀,map_ofNat,
    Complex.conj_ofReal] at y
  rw [y]
  have e : (radicalValue q 1:ℂ)*(2:ℂ)⁻¹^q = 1 - ((3:ℂ)/4)^q := by
    unfold radicalValue
    push_cast
    rw [mul_one,one_mul,mul_one,show (2:ℂ)+2=4 by norm_num,show (2:ℂ)+1=3 by norm_num,
      div_pow,inv_pow,show (4:ℂ)^q = 2^q*2^q by rw [←mul_pow]; norm_num]
    field_simp
  push_cast
  linear_combination -2 * (choose q:ℂ) * e

public lemma head_bound (t : q.Prime) : radicalValue q 1 ^ 2 ≤ (4:ℝ)^q := by
  have v := radical_pos one_pos t.pos
  have d : radicalValue q 1 ≤ (2:ℝ)^q := by
    rw [radicalValue,Nat.cast_one,mul_one,one_mul,mul_one,
      div_le_iff₀ (by positivity),←mul_pow]
    norm_num
  rw [show (4:ℝ)^q = ((2:ℝ)^q)^2 by rw [pow_right_comm]; norm_num]
  exact pow_le_pow_left₀ v.le d _

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
