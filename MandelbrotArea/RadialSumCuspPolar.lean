module

public import MandelbrotArea.RadialSumCuspMarkov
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
# Reduction of the principal multiplier terms to the normalized energy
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

public lemma entry (h : 0 < j) (e : j ≤ m) :
    coeff (Rotation.regular (m-1) 1) (m-j) = (binom j m:ℂ) := by
  have y := Compare.entry h (m-j)
  rw [Nat.add_sub_cancel' e] at y
  rw [binom,ite_eq_left e];exact y

public lemma reversed (t : 0 < q) (h : j ≤ m) :
    scaleAt q^(m-j) / scaleAt q^m = 1/(amp q:ℂ)^(2*j) := by
  have a := Complex.ofReal_ne_zero.mpr (a_pos t).ne'
  have b : scaleAt q = (amp q:ℂ)^2 := by rw [scaleAt,argument_one,Complex.ofReal_pow,amp]
  rw [b,pow_sub₀ _ (pow_ne_zero 2 a) h,pow_mul]
  field_simp

public lemma selected_eq (t : 0 < q) (u : 0 < m) (e : j ≤ m) (n : ℕ) :
    (level q:ℂ)^m * Rotation.scale (m-1) *
      (scaleAt q^(m-j) / scaleAt q^m * selected n m (Rotation.regular (m-1) 1) (m-j)) =
      if n ∣ j then (π:ℂ) * energy q j m else 0 := by
  rw [selected,show Rotation.separation m (m-j)=j by unfold Rotation.separation;omega]
  split
  · rcases Nat.eq_zero_or_pos j with rfl|h
    · simp [Rotation.energy,energy]
    rw [Rotation.energy,entry h e,Complex.conj_ofReal,reversed t e,Rotation.scale,
      show (↑(m-1):ℂ)+1=↑m by exact_mod_cast Nat.sub_add_cancel u,
      Nat.cast_sub e,energy,coin,level]
    push_cast
    rw [pow_mul,pow_right_comm (amp q:ℂ),pow_right_comm (floorRadius q:ℂ)]
    ring
  simp

public lemma polar_eq (t : 0 < q) (u : 0 < m) (n : ℕ) :
    (level q:ℂ)^m * Rotation.scale (m-1) *
      Deform.polar (m-1) 1 n (scaleAt q) =
      ∑ j ∈ Finset.range (m+1), if n ∣ j then (π:ℂ)*energy q j m else 0 := by
  rw [Deform.polar,Rotation.shift,ite_eq_left rfl,Nat.sub_add_cancel u,
    Deform.principal,Finset.mul_sum,←Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j e ↦ ?_
  rw [Nat.add_sub_cancel]
  exact selected_eq t u (Nat.le_of_lt_succ (Finset.mem_range.mp e)) n

@[expose] public def part (q m n : ℕ) : ℂ :=
  if q ∣ n then (level q:ℂ)^m * Deform.boundary (m-1) n (scaleAt q) else 0

public theorem part_eq (t : 0 < q) (u : 0 < m) (n : ℕ) :
    part q m n = ∑ j ∈ Finset.range (m+1), paid q n j * (π:ℂ) * energy q j m := by
  rcases Nat.eq_zero_or_pos n with rfl|h
  · simp [part,Deform.boundary,paid_zero]
  rw [part]
  split
  next y =>
    rw [Deform.boundary,Finset.sum_eq_single_of_mem 1
      (Nat.mem_divisors.mpr ⟨one_dvd _,h.ne'⟩),Nat.div_one,pow_one,mul_left_comm,
      ←mul_assoc ((level q:ℂ)^m),polar_eq t u,Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [paid,ite_eq_left y]
      split <;> ring
    intro p _ e
    rw [off_main_polar e,mul_zero,mul_zero]
  next y => simp [paid,y]

public lemma energy_bound (t : q.Prime) (j m : ℕ) : energy q j m ≤ m := by
  rcases Nat.eq_zero_or_pos j with rfl|h
  · simp [energy]
  rcases Nat.eq_zero_or_pos m with rfl|e
  · simp [energy]
  have a := (prob_sum t h).summable.le_tsum m (fun i _ ↦ prob_nonneg t.pos j i)
  rw [(prob_sum t h).tsum_eq] at a
  have b : energy q j m = (m:ℝ)/j * prob q j m ^ 2 := by
    rw [energy,prob]
    field_simp
  rw [b]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (prob_nonneg t.pos _ _) a)).trans
      (div_le_self (by positivity) (by exact_mod_cast h))

public lemma paid_bound (q n j : ℕ) : ‖paid q n j‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl|u
  · simp [paid_zero]
  have a := (Rotation.coefficient_bound 1 n).trans (div_le_self zero_le_one
    (by exact_mod_cast u))
  rw [paid]
  split_ifs <;> first | exact a | simp

public lemma part_bound (t : q.Prime) (u : 0 < m) (n : ℕ) :
    ‖part q m n‖ ≤ 2*π*(m:ℝ)^2 := by
  rw [part_eq t.pos u]
  have h (j : ℕ) : ‖paid q n j * (π:ℂ) * energy q j m‖ ≤ π*m := by
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le,Real.norm_of_nonneg (energy_nonneg _ _ _)]
    exact mul_le_mul (mul_le_of_le_one_left Real.pi_pos.le (paid_bound _ _ _))
      (energy_bound t j m) (energy_nonneg _ _ _) Real.pi_pos.le
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ h j)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add_one]
  have b : (m:ℝ)+1 ≤ 2*m := by linarith [show 1 ≤ (m:ℝ) by exact_mod_cast u]
  exact (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ π*m)).trans_eq (by ring)

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
