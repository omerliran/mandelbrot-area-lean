module

public import MandelbrotArea.RadialSumBandHead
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
# The unique polar summand throughout the first transfer window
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

public lemma regular_entry (t : Window q r) :
    coeff (Rotation.regular (q+r-1) 1) r = (main q r:ℂ) := by
  have a := t.pos
  rw [main_coeff,Nat.sub_add_cancel (by omega : 1 ≤ q+r),main,D_eq,
    add_comm r (q+r-1),Nat.choose_symm_add]
  push_cast
  rw [pow_add]
  field_simp

public lemma power_entry (t : Window q r) :
    scaleAt q^r / scaleAt q^(q+r) = (q:ℂ)^4 := by
  have l := pow_ne_zero r (scale_inside t.pos).1
  have u : (q:ℂ) ≠ 0 := by exact_mod_cast t.pos.ne'
  rw [pow_add,scale_power t.pos]
  field_simp

public lemma polar_main (t : Window q r) :
    Deform.polar (q+r-1) 1 q (scaleAt q) = -(q:ℂ) * (main q r:ℂ)^2 * q^4 := by
  have a := t.pos
  have y := t.less
  rw [Deform.polar,Rotation.shift,ite_eq_left rfl,Nat.sub_add_cancel (by omega : 1 ≤ q+r),
    Deform.principal,Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr (by omega : r < q+r+1))]
  · rw [power_entry t,selected,show Rotation.separation (q+r) r=q by unfold Rotation.separation;omega,
      ite_eq_left (dvd_refl _),Rotation.energy,regular_entry t,Complex.conj_ofReal,Nat.cast_add]
    ring
  intro i e h
  have b := Finset.mem_range.mp e
  rw [selected]
  split
  next v =>
    rcases Nat.eq_zero_or_pos (Rotation.separation (q+r) i) with u|u
    · have l : i=q+r := by unfold Rotation.separation at u;omega
      simp [Rotation.energy,l]
    have p := prime_multiple u (show Rotation.separation (q+r) i < 2*q by
      unfold Rotation.separation;omega) v
    exact False.elim (h (by unfold Rotation.separation at p;omega))
  rw [mul_zero]

public theorem prime_polar (t : Window q r) :
    Deform.boundary (q+r-1) q (scaleAt q) =
      (Rotation.weight q:ℂ)*Rotation.scale (q+r-1)*((main q r:ℂ)^2*q^4) := by
  rw [Deform.boundary,Finset.sum_eq_single_of_mem 1
    (Nat.mem_divisors.mpr ⟨one_dvd _,t.prime.ne_zero⟩),Nat.div_one,pow_one,polar_main t,
    Forward.unit t.prime]
  · have v : (q:ℂ) ≠ 0 := by exact_mod_cast t.prime.ne_zero
    field_simp
  intro p _ e
  rw [off_main_polar e,mul_zero,mul_zero]

public theorem polar_eq (t : Window q r) (e : 0 < d) :
    Deform.boundary (q+r-1) (q*d) (scaleAt q) =
      (Rotation.weight (q*d):ℂ)*Rotation.scale (q+r-1)*
        (if d=1 then (main q r:ℂ)^2*(q:ℂ)^4 else 0) := by
  by_cases y : d=1
  · subst d
    rw [mul_one,ite_eq_left rfl,prime_polar t]
  rw [ite_eq_right y,mul_zero,Deform.boundary]
  refine Finset.sum_eq_zero fun p a ↦ ?_
  have b : q+r-1+1 < p*(q*d/p) := by
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors a),Nat.sub_add_cancel (Nat.add_pos_left t.pos r),
      mul_comm q]
    exact t.less.trans_le (Nat.mul_le_mul_right _ (by omega))
  rw [Deform.polar_support p b,mul_zero,mul_zero]

end TracePair.Band

end
end MandelbrotArea.Periods.RadialSum
