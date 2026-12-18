module

public import MandelbrotArea.ContactSignal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Recovering the nearest distance despite cancellation

A finite set of powers gives a factor of two. Allowing the base
exponent to vary gives the exact open-disk test.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

namespace LocalSize
open scoped ComplexConjugate
variable {a b : ℂ} {δ : ℝ}


open CenterCount

public lemma crossing (e : critical n c ≠ 0) (v : critical n a = 0)
    (b : 0 < m) (h : (4*2^n:ℝ) * dist c a ^ m ≤ r^m) :
    ∃ i < 4*2^n, (2:ℝ)^n < r^(m*(i+1)) * ‖moment c n (m*(i+1)-1)‖ := by
  have u : a ∈ params n 0 := by rwa [mem (Nat.zero_le n),CenterCount.at_zero]
  obtain ⟨z,j,d⟩ := (params n 0).exists_min_image (fun y ↦ ‖c-y‖) ⟨a,u⟩
  obtain ⟨i,l,w⟩ := strong_moment e j d m
  have q : 1 ≤ m*(i+1) := Nat.mul_pos b (Nat.succ_pos i)
  have y : 4*(2:ℝ)^n * ‖c-z‖^(m*(i+1)) ≤ r^(m*(i+1)) := by
    have a₀ : 1 ≤ 4*(2:ℝ)^n := one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by norm_num))
    have t := pow_le_pow_right₀ a₀ (show 1 ≤ i+1 from Nat.succ_pos _)
    rw [pow_one] at t
    rw [dist_eq_norm] at h
    rw [pow_mul,pow_mul]
    apply (mul_le_mul_of_nonneg_right t (by positivity)).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (d a u) m) (by positivity)).trans h) _
  refine ⟨i,l,?_⟩
  rw [power_sums e,Nat.sub_add_cancel q]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right y (norm_nonneg _))
  linarith only [mul_lt_mul_of_pos_left w (show 0 < (2:ℝ)^n by positivity)]

public theorem signal (e : critical n c ≠ 0) (v : critical n a = 0)
    (h : dist c a ≤ r/2) : Signal c n r := by
  apply crossing (m:=n+2) e v (Nat.succ_pos _)
  have k : 2*dist c a ≤ r := by linarith
  have t := pow_le_pow_left₀ (by positivity) k (n+2)
  rw [mul_pow,pow_add (2:ℝ)] at t
  norm_num at t
  rwa [mul_comm 4]

public theorem moment_iff (e : critical n c ≠ 0) (p : 0 < r) :
    (∃ j, (2:ℝ)^n < r^(j+1) * ‖moment c n j‖) ↔ ∃ a ∈ ball c r, critical n a = 0 := by
  constructor
  · rintro ⟨j,t⟩
    exact detects e p t
  rintro ⟨a,h,v⟩
  have d : 0 < dist c a := dist_pos.mpr (fun z ↦ e (z.symm ▸ v))
  have y : 1 < r/dist c a := by rw [one_lt_div d,dist_comm]; exact mem_ball.mp h
  have t := (tendsto_pow_atTop_atTop_of_one_lt y).eventually_ge_atTop (4*2^n)
  obtain ⟨k,q,w⟩ := (t.and (eventually_gt_atTop 0)).exists
  rw [div_pow,le_div_iff₀ (by positivity)] at q
  obtain ⟨i,_,b⟩ := crossing e v w q
  refine ⟨k*(i+1)-1,?_⟩
  rwa [Nat.sub_add_cancel (show 1 ≤ k*(i+1) from Nat.mul_pos w (Nat.succ_pos _))]

end LocalSize

end
end MandelbrotArea.Periods.Renorm.Visits
