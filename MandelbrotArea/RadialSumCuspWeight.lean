module

public import MandelbrotArea.RadialSumCuspLevy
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
# The exact divisor sum at a negative Fourier mode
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

public lemma coefficient_step (t : q.Prime) (e : 0 < d) :
    Rotation.coefficient 1 (q*d) =
      -((Rotation.weight q/q:ℝ):ℂ)*((d*localSeries q d:ℝ):ℂ) := by
  have b := Deform.coefficient_mul 1 q d
  rw [one_mul,Rotation.coefficient_eq q d,selector,Rotation.unitary,
    ite_eq_left (Nat.coprime_one_right _),mu,ArithmeticFunction.moebius_apply_prime t] at b
  have i : (↑(q*d):ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos t.pos e).ne'
  have j : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  rw [(div_eq_iff i).mp b]
  push_cast
  field_simp

public theorem filtered (t : q.Prime) (j : ℕ) :
    ∑ n ∈ j.divisors, (if q ∣ n then Rotation.coefficient 1 n else 0) = -(amount q j:ℂ) := by
  by_cases h : q ∣ j
  · obtain ⟨k,rfl⟩ := h
    rw [amount,ite_eq_left (dvd_mul_right q k),Nat.mul_div_cancel_left _ t.pos,levy_eq,
      Complex.ofReal_mul,Complex.ofReal_sum,←neg_mul,Finset.mul_sum,←Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun d _ ↦ q*d) ?_ ?_ ?_ ?_
    · intro d e
      have a := Nat.mem_divisors.mp e
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left q a.1,mul_ne_zero t.ne_zero a.2⟩,dvd_mul_right _ _⟩
    · intro d _ b _ g
      exact Nat.eq_of_mul_eq_mul_left t.pos g
    · intro n e
      obtain ⟨a,d,b⟩ := Finset.mem_filter.mp e
      subst n
      have c := Nat.mem_divisors.mp a
      exact ⟨d,Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left t.pos).mp c.1,
        right_ne_zero_of_mul c.2⟩,rfl⟩
    · exact fun _ e ↦ (coefficient_step t (Nat.pos_of_mem_divisors e)).symm
  rw [amount,ite_eq_right h,Complex.ofReal_zero,neg_zero]
  exact Finset.sum_eq_zero fun n e ↦ ite_eq_right
    (fun d ↦ h (d.trans (Nat.dvd_of_mem_divisors e)))

@[expose] public def paid (q n j : ℕ) :=
  if q ∣ n then if n ∣ j then Rotation.coefficient 1 n else 0 else 0

public lemma paid_zero (q j : ℕ) : paid q 0 j = 0 := by simp [paid,Rotation.coefficient]

public lemma paid_sum (t : q.Prime) (u : 0 < j) (h : j ≤ n) :
    ∑ d ∈ Finset.range (n+1), paid q d j = -(amount q j:ℂ) := by
  rw [←filtered t j]
  have a : j.divisors ⊆ Finset.range (n+1) := fun i e ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.divisor_le e).trans h))
  rw [←Finset.sum_subset a (f:=fun d ↦ paid q d j)]
  · exact Finset.sum_congr rfl (fun d e ↦ by rw [paid,ite_eq_left (Nat.dvd_of_mem_divisors e)])
  intro d _ e
  have v : ¬ d ∣ j := fun i ↦ e (Nat.mem_divisors.mpr ⟨i,u.ne'⟩)
  simp [paid,v]

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
