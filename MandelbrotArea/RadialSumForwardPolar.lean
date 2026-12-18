module

public import MandelbrotArea.RadialSumForwardTail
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
# The polar term and the first inverse pair for a prime return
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

public lemma polar_main (t : 0 < q) :
    Deform.polar (q-1) 1 q (scaleAt q) = -(q:ℂ) * 4^q * q^4 := by
  rw [Deform.polar,Rotation.shift,ite_eq_left rfl,Nat.sub_add_cancel t,Deform.principal,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos q))]
  · rw [selected,Rotation.separation,Nat.sub_zero,Nat.zero_sub,Nat.add_zero,ite_eq_left (dvd_refl _),
      Rotation.energy,main_coeff,Nat.sub_add_cancel t,Nat.zero_add,Nat.choose_self,Nat.cast_one,Nat.cast_zero,
      zero_sub,pow_zero,pow_zero,scale_power t]
    simp only [map_pow,map_ofNat,mul_one,div_one,inv_pow,
      one_div,inv_inv]
    rw [show (4:ℂ)^q = 2^q * (2:ℂ)^q by rw [←mul_pow]; norm_num]
    ring
  intro i e h
  have b := Finset.mem_range.mp e
  rw [selected]
  split
  next y =>
    have u : Rotation.separation q i = 0 := Nat.eq_zero_of_dvd_of_lt y (by unfold Rotation.separation; omega)
    have p : i=q := by unfold Rotation.separation at u; omega
    simp [Rotation.energy,p]
  rw [mul_zero]

public lemma unit (t : q.Prime) : Rotation.coefficient 1 q = -(Rotation.weight q:ℂ) / q := by
  simp [Rotation.coefficient,Rotation.unitary,mu,ArithmeticFunction.moebius_apply_prime t]

public lemma off_main_polar (h : p ≠ 1) (j d : ℕ) (z : ℂ) : Deform.polar j p d z = 0 := by
  simp [Deform.polar,Deform.principal,Rotation.shift,h,selected,Rotation.energy]

public theorem prime_polar (t : q.Prime) :
    Deform.boundary (q-1) q (scaleAt q) =
      (Rotation.weight q:ℂ)*Rotation.scale (q-1)*(4^q*q^4) := by
  rw [Deform.boundary,Finset.sum_eq_single_of_mem 1
    (Nat.mem_divisors.mpr ⟨one_dvd _,t.ne_zero⟩),Nat.div_one,pow_one,polar_main t.pos,unit t]
  · have v : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
    field_simp
  intro p _ e
  rw [off_main_polar e,mul_zero,mul_zero]

public theorem polar_eq (t : q.Prime) (e : 0 < d) :
    Deform.boundary (q-1) (q*d) (scaleAt q) =
      (Rotation.weight (q*d):ℂ)*Rotation.scale (q-1)*(if d=1 then (4:ℂ)^q*(q:ℂ)^4 else 0) := by
  by_cases y : d=1
  · subst d
    rw [mul_one,ite_eq_left rfl,prime_polar t]
  rw [ite_eq_right y,mul_zero,Deform.boundary]
  refine Finset.sum_eq_zero fun p a ↦ ?_
  have b : q-1+1 < p*(q*d/p) := by
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors a),Nat.sub_add_cancel t.pos]
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < d by omega) t.pos
  rw [Deform.polar_support p b,mul_zero,mul_zero]

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
