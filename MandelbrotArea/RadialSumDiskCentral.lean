module

public import MandelbrotArea.RadialSumDiskLocal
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
# A central binomial envelope for all reciprocal transfer traces
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Disk

open Susceptibility Rotation Forward Transfer Deform
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

@[expose] public def stair (m i : ℕ) := (2:ℝ)^i * ((2*m-i).choose m:ℝ)

public lemma stair_nonneg (m i : ℕ) : 0 ≤ stair m i := by unfold stair;positivity

public lemma stair_zero (t : 0 < m) (e : m < i) : stair m i = 0 := by
  rw [stair,Nat.choose_eq_zero_of_lt (by omega : 2*m-i < m),Nat.cast_zero,mul_zero]

public lemma stair_step (t : 0 < m) (e : i ≤ m) :
    (m:ℝ) * (stair m i - stair m (i+1)) =
      (2:ℝ)^i * (i:ℝ) * ((m-1+(m-i)).choose (m-i):ℝ) := by
  let p := m-1+(m-i)
  have y : (p:ℕ).choose m * m = p.choose (m-i) * (m-i) := by
    have v := Nat.choose_succ_right_eq p (m-1)
    rw [Nat.sub_add_cancel t,show p-(m-1)=m-i by unfold p;omega,
      show p.choose (m-1)=p.choose (m-i) by unfold p;rw [Nat.choose_symm_add]] at v
    exact v
  have u : (p.choose m:ℝ)*m = (p.choose (m-i):ℝ) * ((m:ℝ)-i) := by
    rw [← Nat.cast_sub e]
    exact_mod_cast y
  have d : (2*m-i).choose m = p.choose (m-i) + p.choose m := by
    have a := Nat.choose_succ_succ p (m-1)
    rw [show 2*m-i=p+1 by unfold p;omega]
    rwa [show (m-1).succ=m by omega,
      show p.choose (m-1)=p.choose (m-i) by unfold p;rw [Nat.choose_symm_add]] at a
  rw [stair,stair,d,Nat.cast_add,pow_succ,show 2*m-(i+1)=p by unfold p;omega]
  change (m:ℝ) * _ = (2:ℝ)^i * (i:ℝ) * (p.choose (m-i):ℝ)
  linear_combination -(2:ℝ)^i * u

public lemma stair_antitone (t : 0 < m) : Antitone (stair m) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  rcases le_or_gt i m with e|e
  · have b := stair_step t e
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (b.symm ▸ (by positivity))
      (by positivity : 0 < (m:ℝ)))
  rw [stair_zero t e,stair_zero t (by omega : m < i+1)]

public lemma stair_initial (m : ℕ) : stair m 0 = ((2*m).choose m:ℝ) := by simp [stair]

variable (M : Motion n)

public lemma small_off (h : m < n*p) : coeff (small M p) m = 0 := by
  have a : small M p = fun c ↦ c^(n*p) * (2 * Post.ratioAt M c)^(n*p) := by
    funext c
    rw [Forward.small,Post.mark,mul_left_comm (2:ℂ) c,mul_pow]
  rw [a,coeff_shift ((analyticAt_const.fun_mul (Post.ratio_analytic M)).fun_pow _),
    ite_eq_right (Nat.not_le.mpr h)]

public theorem small_stair (t : 0 < m) (u : 0 < p) :
    coeff (small M p) m = ((stair m (n*p)-stair m (n*p+1):ℝ):ℂ) := by
  rcases le_or_gt (n*p) m with e|e
  · apply mul_left_cancel₀ (by exact_mod_cast t.ne' : (m:ℂ) ≠ 0)
    rw [small_formula M u e]
    exact_mod_cast (stair_step t e).symm
  rw [small_off M e,stair_zero t e,stair_zero t (by omega : m < n*p+1),sub_self,Complex.ofReal_zero]

public theorem trace_stair (h : 0 < n) (t : 0 < m) (v : 3*m < 2^n) :
    closed 1 n m = ((∑ i ∈ Finset.range m,
      (stair m (n*(i+1))-stair m (n*(i+1)+1)):ℝ):ℂ) := by
  obtain ⟨N⟩ := has_motion h
  rw [local_sum N t v,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ small_stair N t (Nat.succ_pos _)

public theorem trace_central (h : 0 < n) (t : 0 < m) (v : 3*m < 2^n) :
    ‖closed 1 n m‖ ≤ ((2*m).choose m:ℝ) := by
  have a := stair_antitone t
  rw [trace_stair h t v,Complex.norm_real,Real.norm_of_nonneg
    (Finset.sum_nonneg (fun i _ ↦ sub_nonneg.mpr (a (Nat.le_succ _)))),←stair_initial]
  have b (i : ℕ) (_ : i ∈ Finset.range m) :
      stair m (n*(i+1))-stair m (n*(i+1)+1) ≤
        stair m (n*i+1)-stair m (n*(i+1)+1) :=
    sub_le_sub (a (by rw [Nat.mul_succ];omega)) le_rfl
  refine (Finset.sum_le_sum b).trans ?_
  rw [Finset.sum_range_sub' (f:=fun i ↦ stair m (n*i+1))]
  exact (sub_le_self _ (stair_nonneg _ _)).trans (a (Nat.zero_le _))

public theorem short_universal (j : ℕ) (e : n ∣ d) (u : 0 < d) :
    ‖Rotation.short j n d‖ ≤ 15*(↑(j+1):ℝ)^2 * 4^(j+1) := by
  have h := Nat.pos_of_dvd_of_pos e u
  rcases le_or_gt (2^n) (3*(j+1)) with a|a
  · have l : (2:ℝ)^n ≤ 3*(↑(j+1):ℝ) := by exact_mod_cast a
    refine (short_bound j e u).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l
      (by positivity : 0 ≤ 5*(↑(j+1):ℝ))) (by positivity :
        0 ≤ (4:ℝ)^(j+1))).trans_eq (by ring)
  obtain ⟨k,rfl⟩ := e
  have y := short_trace h (Nat.succ_pos j) a (Nat.pos_of_mul_pos_left u)
  have b : (↑((2*(j+1)).choose (j+1)):ℝ) ≤ 4^(j+1) := by
    rw [show (4:ℝ) = 2^2 by norm_num,←pow_mul]
    exact_mod_cast Nat.choose_le_two_pow _ _
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel] at y
  refine y.trans (mul_le_mul ?_ ((trace_central h (Nat.succ_pos j) a).trans b)
    (norm_nonneg _) (by positivity))
  have l : 1 ≤ (↑(j+1):ℝ) := by exact_mod_cast Nat.succ_pos j
  nlinarith

end TracePair.Disk

end
end MandelbrotArea.Periods.RadialSum
