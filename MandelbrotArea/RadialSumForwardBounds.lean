module

public import MandelbrotArea.RadialSumForwardPrime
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
# Bounds for the chart sums away from the first inverse pair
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

open LogMean Rotation

public lemma main_bound (j m : ℕ) : ‖fixedTerm j m‖ ≤ 4^(j+1) := by
  rw [fixedTerm,norm_mul,norm_pow,norm_inv,Complex.norm_ofNat,Complex.norm_natCast]
  have b : (↑((m+2*j+1).choose j):ℝ) ≤ (2:ℝ)^(m+2*j+1) := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
  rw [show m+2*j+1=m+(2*j+1) by omega,pow_add,inv_pow,inv_mul_cancel_left₀ (by norm_num),
    show (4:ℝ)=2^2 by norm_num,←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

public lemma summand_bound (j : ℕ) (e : 1 < period U) (h : 0 < k) :
    ‖coeff (Common.value j U) k‖ ≤ (↑(j+1):ℝ)*4^(j+1+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [Common.entry_eq j k e,norm_mul,norm_mul,norm_neg,norm_pow,norm_neg,norm_one,one_pow,
    mul_one,←Nat.cast_succ,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (Post.channel_bound e _ _) (Nat.cast_nonneg _)

public lemma aggregate_bound (j : ℕ) (d : n ∣ m) (h : 0 < m) :
    ‖Common.aggregate j n m‖ ≤ 2^n * ((↑(j+1):ℝ)*4^(j+1+1)) := by
  have y : Common.aggregate j n m = ∑ U ∈ Post.grid n, coeff (Common.value j U) (m/period U) := by
    rw [Common.aggregate,Post.grid,Finset.sum_biUnion (Post.separate_grid n)]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun U e ↦ ?_
    rw [Collar.mem_block.mp e]
  have b (U : ↑components) (e : U ∈ Post.grid n) :=
    summand_bound j (Post.grid_iff.mp e).1 (Nat.div_pos (Nat.le_of_dvd h
      ((Post.grid_iff.mp e).2.1.trans d)) (period_pos U))
  rw [y]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum b)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Post.grid_count n) (by positivity)

public theorem short_bound (j : ℕ) (d : n ∣ m) (h : 0 < m) :
    ‖Rotation.short j n m‖ ≤ 2^n * (5*(↑(j+1):ℝ)) * 4^(j+1) := by
  rw [Rotation.short]
  refine (norm_add_le _ _).trans ((add_le_add (aggregate_bound j d h) (main_bound j m)).trans ?_)
  have v : 1 ≤ (2:ℝ)^n * (↑(j+1):ℝ) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (by exact_mod_cast Nat.succ_pos j)
  rw [pow_succ (4:ℝ) (j+1)]
  nlinarith only [mul_le_mul_of_nonneg_right v (show 0 ≤ (4:ℝ)^(j+1) by positivity)]

public lemma radical_base (e : 1 < k) :
    (2+2*(k:ℝ)) ≤ (3/2:ℝ)*2^k := by
  induction k,e using Nat.le_induction with
  | base => norm_num
  | succ k e ih =>
    push_cast
    rw [pow_succ]
    linarith

public lemma radical_bound (n : ℕ) (e : 1 < k) :
    radicalValue n k ≤ (3/2:ℝ)^n := by
  have b := pow_le_pow_left₀ (by positivity) (radical_base e) n
  rw [mul_pow,pow_right_comm (2:ℝ),← pow_mul] at b
  have a : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  rw [radicalValue,div_le_iff₀ (by positivity)]
  refine (sub_le_self _ (by positivity)).trans (b.trans ?_)
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) a) (by positivity)

public lemma wall_channel (u : 0 < q) (h : 0 < d*k) :
    channel (q-1) (q*d) k q = mu d * (radicalValue q (d*k):ℂ) := by
  rw [channel,Nat.mul_div_cancel_left _ u,mul_assoc,short_wall u h,radicalValue]
  push_cast
  rfl

public lemma wall_bound (u : 0 < q) (h : 1 < d*k) :
    ‖channel (q-1) (q*d) k q‖ ≤ (3/2:ℝ)^q := by
  rw [wall_channel u (by omega : 0 < d*k),norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Common.mu_le _)).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (radical_pos (by omega) u).le]
  exact radical_bound _ h

public lemma divisor_bound (u : 0 < q) (e : 0 < d) (v : 0 < k) :
    ‖channel (q-1) (q*d) k d‖ ≤ 2^d*(5*(q:ℝ))*4^q := by
  rw [channel,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Common.mu_le _)).trans ?_
  simpa only [Nat.sub_add_cancel u] using short_bound (q-1)
    (dvd_mul_of_dvd_left (dvd_mul_left d q) k) (Nat.mul_pos (Nat.mul_pos u e) v)

public lemma small_pair (u : 0 < q) (e : 0 < d) (v : 0 < k) (h : 1 < d*k)
    {r : ℕ} (b : r = d ∨ r = q) :
    ‖channel (q-1) (q*d) k r‖ ≤ 2^d*(5*(q:ℝ))*4^q := by
  rcases b with b|b
  · subst r
    exact divisor_bound u e v
  subst r
  refine (wall_bound u h).trans ((pow_le_pow_left₀ (by norm_num) (by norm_num :
    (3/2:ℝ) ≤ 4) q).trans ?_)
  have a : 1 ≤ (q:ℝ) := by exact_mod_cast u
  exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (by linarith))

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
