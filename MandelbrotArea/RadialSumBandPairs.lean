module

public import MandelbrotArea.RadialSumBandPolar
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
# Uniform bounds on all transfer pairs above the prime gap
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

public lemma prime_bound (t : Window q r) (h : 1 < d*k) :
    ‖Forward.channel (q+r-1) (q*d) k q‖ ≤ loss q r := by
  rw [Forward.channel,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Common.mu_le _)).trans ?_
  rw [mul_assoc]
  exact high_bound t h

public lemma companion (t : Window q r) (e : 0 < d) (u : 0 < k) (h : 1 < d*k)
    (b : s=d ∨ s=q) :
    ‖Forward.channel (q+r-1) (q*d) k s‖ ≤ 2^d * (5*(↑(q+r):ℝ)) * 4^(q+r) := by
  rcases b with rfl|rfl
  · rw [Forward.channel,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Common.mu_le _)).trans ?_
    simpa only [Nat.sub_add_cancel (Nat.add_pos_left t.pos r)] using short_bound (q+r-1)
      (dvd_mul_of_dvd_left (dvd_mul_left s q) k) (Nat.mul_pos (Nat.mul_pos t.pos e) u)
  have y : (1:ℝ) ≤ 2^d * (5*(↑(s+r):ℝ)) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_mul_of_one_le_of_one_le (by norm_num)
      (by exact_mod_cast Nat.add_pos_left t.pos r))
  exact (((prime_bound t h).trans (loss_main t)).trans (main_coarse _ _)).trans
    (le_mul_of_one_le_left (by positivity) y)

public lemma link_bound (t : Window q r) (e : 0 < d) (u : 0 < k) (h : 1 < d*k)
    (b : s ∈ (q*d).divisors) (l : p ∈ (q*d).divisors) :
    ‖Forward.link (q+r-1) (q*d) k s p‖ ≤ 2^d * (5*(↑(q+r):ℝ)) * expense q r := by
  have a := expense_pos q r
  by_cases i : Forward.link (q+r-1) (q*d) k s p = 0
  · rw [i,norm_zero]; positivity
  have j := t.pos
  have g := t.less
  have y := prime_link t.prime (show q+r-1+1 < 2*q by omega) u b l i
  rw [Forward.link]
  split
  · rw [norm_mul,Complex.norm_conj,←expense_eq]
    rcases y with ⟨v,x⟩|⟨v,x⟩
    · rw [v,mul_comm,←mul_assoc]
      exact mul_le_mul (companion t e u h x) (prime_bound t h) (norm_nonneg _) (by positivity)
    rw [v,←mul_assoc]
    exact mul_le_mul (companion t e u h x) (prime_bound t h) (norm_nonneg _) (by positivity)
  rw [norm_zero]
  positivity

public theorem remainder_bound (t : Window q r) (e : 0 < d) (u : 0 < k) (h : 1 < d*k) :
    ‖Rotation.combined (q+r-1) (q*d) k‖ ≤ 2^d * (20*(↑(q+r):ℝ)) * expense q r := by
  have a := t.pos
  have z := t.less
  have i := expense_pos q r
  have y := (Nat.mul_pos a e).ne'
  let B := ({q,d} : Finset ℕ)
  have l : B ⊆ (q*d).divisors := Finset.insert_subset
    (Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,y⟩)
    (Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,y⟩))
  have g : (B.card:ℝ) ≤ 2 := by exact_mod_cast (show B.card ≤ 2 from Finset.card_le_two)
  rw [doublet t.prime (show q+r-1+1 < 2*q by omega) u e]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun x j ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s w ↦ link_bound t e u h (l j) (l w)))))).trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul]
  have w := mul_le_mul g g (Nat.cast_nonneg _) (by norm_num)
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right w (by positivity)).trans ?_
  exact le_of_eq (by ring)

end TracePair.Band

end
end MandelbrotArea.Periods.RadialSum
