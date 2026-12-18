module

public import MandelbrotArea.RadialSumCompareTrace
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
# Uniform short-trace estimates beyond the first band
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Compare

open Susceptibility Rotation Forward Transfer Deform Disk
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

@[expose] public def Frame (q r : ℕ) : Prop := q.Prime ∧ 4 ≤ q ∧ 3*(q+r)<2^q

public lemma Frame.prime (t : Frame q r) : q.Prime := t.1
public lemma Frame.large (t : Frame q r) : 4 ≤ q := t.2.1
public lemma Frame.pos (t : Frame q r) : 0 < q := t.prime.pos
public lemma Frame.total (t : Frame q r) : 0 < q+r := Nat.add_pos_left t.pos _
public lemma Frame.order (t : Frame q r) : 3*(q+r)<2^q := t.2.2

@[expose] public def size (q r : ℕ) := (↑(q+r):ℝ)^2 * stair (q+r) q

public lemma size_nonneg (q r : ℕ) : 0 ≤ size q r :=
  mul_nonneg (by positivity) (stair_nonneg _ _)

public lemma size_bound (t : Frame q r) :
    size q r ≤ 2*(↑(q+r):ℝ)^2 * Band.main q r :=
  (mul_le_mul_of_nonneg_left (stair_bounds t.pos r).2 (sq_nonneg _)).trans_eq (by ring)

public lemma second_le (t : Frame q r) :
    scaledTrace q (q+r) 1 ≤ size q r * gaussian (q+r) q :=
  (scaled t.pos (Nat.le_add_right _ _)).trans (mul_le_mul_of_nonneg_right
    (leading t.pos t.total t.order) (gaussian_pos _ _).le)

public lemma prime_short (t : Frame q r) :
    ‖Rotation.short (q+r-1) q q - (Band.main q r:ℂ)‖ ≤ 2*size q r*gaussian (q+r) q := by
  have b := short_next t.pos t.total t.order 0
  simp only [zero_add,mul_one,Nat.cast_one,div_one] at b
  rw [b,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sub_right_comm]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (scaledTrace_nonneg q (q+r) 1)]
  have y := (first_error t.pos t.order).trans (mul_le_mul_of_nonneg_left
    (stair_drop t.pos (Nat.le_add_right _ _)) (sq_nonneg _))
  rw [←mul_assoc] at y
  exact (add_le_add y (second_le t)).trans_eq (by rw [size];ring)

public lemma short_abs (h : 0 < n) (e : 0 < m) (u : 3*m < 2^n) (k : ℕ) :
    ‖Rotation.short (m-1) n (n*(k+1))‖ ≤ scaledTrace n m k := by
  rw [short_next h e u,Complex.norm_real,Real.norm_of_nonneg
    (div_nonneg (sub_nonneg.mpr (scaledTrace_step h m k)) (Nat.cast_nonneg _))]
  exact (div_le_self (sub_nonneg.mpr (scaledTrace_step h m k))
    (by exact_mod_cast Nat.succ_pos k)).trans (sub_le_self _ (scaledTrace_nonneg _ _ _))

public lemma prime_bound (t : Frame q r) :
    ‖Rotation.short (q+r-1) q q‖ ≤ size q r := by
  have y := short_abs t.pos t.total t.order 0
  rw [zero_add,mul_one] at y
  exact y.trans (leading t.pos t.total t.order)

public theorem short_bound (t : Frame q r) (b : q ∣ n) (y : n ∣ d) (u : q < d) :
    ‖Rotation.short (q+r-1) n d‖ ≤ size q r * gaussian (q+r) q := by
  have a := t.pos.trans u
  have h := Nat.pos_of_dvd_of_pos y a
  have z := Nat.le_of_dvd h b
  have l := t.order.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) z)
  obtain ⟨k,rfl⟩ := y
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_mul_pos_left a).ne'
  refine (short_abs h t.total l k).trans ?_
  have e := antitone_nat_of_succ_le (scaledTrace_step h (q+r))
  by_cases g : n=q
  · subst n
    exact (e (show 1 ≤ k by by_contra i;rw [show k=0 by omega,Nat.succ_eq_add_one,zero_add,mul_one] at u;omega)).trans
      (second_le t)
  have w : q+q ≤ n := by
    obtain ⟨i,rfl⟩ := b
    have p : 2 ≤ i := by
      by_contra i'
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : i ≤ 1) with rfl|rfl <;> simp_all
    rw [← mul_two]
    exact Nat.mul_le_mul_left _ p
  refine (e (Nat.zero_le k)).trans ((leading h t.total l).trans ?_)
  rw [size,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((stair_antitone t.total w).trans
    (stair_drop t.pos (Nat.le_add_right _ _))) (by positivity)

end TracePair.Compare

end
end MandelbrotArea.Periods.RadialSum
