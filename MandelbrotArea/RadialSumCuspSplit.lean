module

public import MandelbrotArea.RadialSumCuspPolar
public import MandelbrotArea.RadialSumCuspDivergence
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
# The exact singular and regular pieces of each coefficient
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cusp

open Susceptibility Rotation Forward Transfer Deform Disk Endpoint
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

public theorem part_sum (t : q.Prime) (u : 0 < m) :
    ∑ n ∈ Finset.range (m^2+1), part q m n = -(π:ℂ) * load q m := by
  simp only [part_eq t.pos u]
  rw [Finset.sum_comm,load,Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j h ↦ ?_
  rcases Nat.eq_zero_or_pos j with rfl|e
  · simp [bill_first,energy]
  have v : j ≤ m^2 := (Nat.le_of_lt_succ (Finset.mem_range.mp h)).trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  rw [←Finset.sum_mul,←Finset.sum_mul,paid_sum t e v,bill,Complex.ofReal_mul]
  ring

@[expose] public def atom (q m n : ℕ) :=
  (level q:ℂ)^m * channelAt q n (Inner.power m)

@[expose] public def remainder (q m : ℕ) :=
  (∑ n ∈ Finset.range (m^2+1), atom q m n) + (π:ℂ) * load q m

public lemma atom_cut (t : q.Prime) (e : m^2 < n) : atom q m n = 0 := by
  rw [atom,Inner.cut t e,mul_zero]

public lemma atom_zero (t : q.Prime) (n : ℕ) : atom q 0 n = 0 := by
  rw [atom,Inner.zero t,mul_zero]

public lemma remainder_zero (t : q.Prime) : remainder q 0 = 0 := by
  simp [remainder,atom_zero t,load,bill_first]

public lemma remainder_eq (t : q.Prime) (u : 0 < m) :
    remainder q m = ∑ n ∈ Finset.range (m^2+1), (atom q m n - part q m n) := by
  rw [Finset.sum_sub_distrib,part_sum t u,remainder]
  ring

@[expose] public def normal (q : ℕ) : ℝ := 30/π^2 * (q:ℝ)^2

public lemma normal_pos (t : 0 < q) : 0 < normal q := by unfold normal;positivity

public theorem split (t : q.Prime) (m : ℕ) :
    (level q:ℂ)^m * Deform.test q (Inner.power m) =
      (normal q:ℂ) * (remainder q m - (π:ℂ)*load q m) := by
  rw [remainder,add_sub_cancel_right,Deform.test,
    tsum_eq_sum (s:=Finset.range (m^2+1)) (fun n e ↦ Inner.cut t
      (Nat.lt_of_succ_le (Nat.not_lt.mp (mt Finset.mem_range.mpr e)) : m^2 < n)),
    normal]
  simp only [atom,←Finset.mul_sum]
  push_cast
  ring

public lemma cost_bound (u : 0 < m) (e : n ≤ m^2) :
    Disk.cost (m-1) n ≤ 225*π*(m:ℝ)^8 * 16^m := by
  have h : (n:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast e
  rw [Disk.cost,Nat.sub_add_cancel u]
  calc
    _ ≤ π * (((m:ℝ)^2)^2*(225*(m:ℝ)^4*16^m)) := by gcongr
    _ = _ := by ring

public lemma atom_error (t : q.Prime) (u : 0 < m) (e : n ≤ m^2) :
    ‖atom q m n - part q m n‖ ≤ 450*π*(m:ℝ)^8*(16*level q)^m := by
  have a := level_pos t.pos
  rw [atom,channelAt,part]
  by_cases b : q ∣ n
  · obtain ⟨d,rfl⟩ := b
    rw [ite_eq_left (dvd_mul_right _ _),ite_eq_left (dvd_mul_right _ _),← mul_sub,
      norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg a.le]
    rcases Nat.eq_zero_or_pos d with rfl|h
    · simp [Deform.moment,Deform.boundary];positivity
    have y : Inner.power m = inverseMoment (m-1) := by
      funext z
      rw [Inner.power,inverseMoment,show m-1+2=m+1 by omega]
    rw [y]
    have l := (Disk.interior_bound (m-1) t h).trans
      (mul_le_mul_of_nonneg_left (cost_bound u e) (by norm_num : (0:ℝ) ≤ 2))
    refine (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ level q^m)).trans_eq ?_
    rw [mul_pow];ring
  rw [ite_eq_right b,ite_eq_right b,mul_zero,sub_self,norm_zero]
  positivity

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
