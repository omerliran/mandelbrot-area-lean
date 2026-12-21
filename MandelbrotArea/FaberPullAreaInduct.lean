module

public import MandelbrotArea.FaberPullAreaRegion
public import Ray.Analytic.Log
public import Ray.Koebe.Koebe
public import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Linear area decay near the critical point uniformly over all times
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Periods.Susceptibility (tree at_zero)
open Periods.Distortion (ball_area)
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


variable {K B : ℝ}

public theorem past_area {b : ℕ → ℝ} (p : 0 < K) (u : ∀ j, 0 < b j)
    (h : HasSum b B)
    (v : ∀ i < n, ∀ r : ℝ, 0 < r → volume.real (visitors c i r) ≤ K * r) :
    volume.real (past c n b) ≤ K * B := by
  apply (measureReal_biUnion_finset_le (Finset.range n) (fun j ↦ visitors c (n-(j+1)) (b j))).trans
  calc
    _ ≤ ∑ j ∈ Finset.range n, K * b j := by
      refine Finset.sum_le_sum fun j m ↦ v _ ?_ _ (u j)
      have q := Finset.mem_range.mp m
      omega
    _ ≤ K * B := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun i _ ↦ (u i).le) h) p.le

public theorem area_step (a : Regular c) (s : Small c R) (p : 0 < K) (y : 204800 * π ≤ K)
    (v : ∀ i < n, ∀ r : ℝ, 0 < r → volume.real (visitors c i r) ≤ K * r) :
    volume.real (visitors c n (R^2)) ≤ K * R^2 := by
  have r := s.pos
  have b := past_area p (a.charge_pos r) (a.charge_sum R) v
  have e := (cloud_bound a.mem n r (s.size.trans (by norm_num)))
  have f := measure_union_ne_top (cloud_finite c n R) (past_finite c n (charge c R))
  refine (measureReal_mono (covered a s n) f).trans
    ((measureReal_union_le _ _).trans ((add_le_add e b).trans ?_))
  nlinarith only [mul_le_mul_of_nonneg_left s.budget p.le,
    mul_le_mul_of_nonneg_right y (sq_nonneg R),mul_nonneg p.le (sq_nonneg R)]

public theorem uniform_area (a : Regular c) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ r : ℝ, 0 < r → volume.real (visitors c n r) ≤ K*r := by
  obtain ⟨δ,h,v⟩ := a.small
  let K := max (204800 * π) (16 * π / δ^2)
  have p : 0 < K := lt_of_lt_of_le (by positivity : 0 < 204800*π) (le_max_left _ _)
  refine ⟨K,p,fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r q
    by_cases d : Real.sqrt r ≤ δ
    · have u := area_step a (v _ (Real.sqrt_pos.mpr q) d) p (le_max_left _ _) ih
      simpa only [Real.sq_sqrt q.le] using u
    have t : δ^2 ≤ r := by
      have b := pow_le_pow_left₀ h.le (le_of_not_ge d) 2
      rwa [Real.sq_sqrt q.le] at b
    apply (measureReal_mono (visitors_small c n r) (body_finite c)).trans
    exact (body_bound c).trans (((div_le_iff₀ (by positivity : 0 < δ^2)).mp
      (le_max_right (204800*π) (16*π/δ^2))).trans (mul_le_mul_of_nonneg_left t p.le))
end
end MandelbrotArea.Faber.Pull
