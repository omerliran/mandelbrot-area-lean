module

public import MandelbrotArea.CellResidue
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
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Disjoint partition of the horizontal integration range
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

open MeasureTheory
variable {c : ℝ}

@[expose] public def slice (k n : ℕ) := Ioc (cut k n) (cut k (n+1))

public lemma disjoint_slices (k : ℕ) : Pairwise fun i j ↦ Disjoint (slice k i) (slice k j) := by
  intro i j m
  rcases lt_or_gt_of_ne m with v | v
  · exact Ioc_disjoint_Ioc_of_le ((cut_increasing k).monotone v)
  exact (Ioc_disjoint_Ioc_of_le ((cut_increasing k).monotone v)).symm

public lemma all_slices (k : ℕ) : ⋃ n, slice k n = Ioi (cut k 0) := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨n,t⟩
    exact lt_of_le_of_lt ((cut_increasing k).monotone (Nat.zero_le n)) t.1
  intro h
  change cut k 0 < x at h
  have q : ∃ n, x ≤ cut k (n+1) := by
    obtain ⟨n,r⟩ := ((cut_top k).eventually (eventually_ge_atTop x)).exists
    exact ⟨n,r.trans ((cut_increasing k).monotone (Nat.le_succ n))⟩
  refine ⟨Nat.find q,?_,Nat.find_spec q⟩
  cases e : Nat.find q with
  | zero => exact h
  | succ m => exact lt_of_not_ge (Nat.find_min q (by omega : m < Nat.find q))

public lemma covered (m : cut k 0 ≤ x) : ∃ n, x ∈ Icc (cut k n) (cut k (n+1)) := by
  rcases m.eq_or_lt with rfl | v
  · exact ⟨0,left_mem_Icc.mpr ((cut_increasing _).monotone (Nat.zero_le _))⟩
  obtain ⟨n,q⟩ := mem_iUnion.mp (show x ∈ ⋃ n, slice k n by rw [all_slices]; exact v)
  exact ⟨n,Ioc_subset_Icc_self q⟩

public lemma slices_integrable {φ : ℝ → ℂ} {W : ℕ → ℝ}
    (i : ∀ n, IntegrableOn φ (slice k n)) (h : Summable W)
    (b : ∀ n, (∫ x in slice k n, ‖φ x‖) ≤ W n) :
    IntegrableOn φ (Ioi (cut k 0)) := by
  rw [← all_slices]
  apply integrableOn_iUnion_of_summable_integral_norm i
  exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) b h

public lemma slices_sum {φ : ℝ → ℂ} (i : IntegrableOn φ (Ioi (cut k 0))) :
    HasSum (fun n : ℕ ↦ ∫ x in cut k n..cut k (n+1), φ x)
      (∫ x in Ioi (cut k 0), φ x) := by
  have q : IntegrableOn φ (⋃ n, slice k n) := by rwa [all_slices]
  have t := hasSum_integral_iUnion (s:=slice k) (fun _ ↦ measurableSet_Ioc) (disjoint_slices k) q
  rw [all_slices] at t
  exact t.congr_fun (fun n ↦ intervalIntegral.integral_of_le ((cut_increasing k).monotone
    (Nat.le_succ n)))

public lemma cauchy_area {φ : ℝ → ℂ} (v : a ≤ b) (m : 0 ≤ s)
    (q : IntervalIntegrable φ volume a b)
    (p : ∀ x ∈ Icc a b, ‖φ x‖ ≤ s / (1+(x-c)^2)) :
    (∫ x in Ioc a b, ‖φ x‖) ≤ π*s := by
  have i : IntervalIntegrable (fun x ↦ s / (1+(x-c)^2)) volume a b :=
    (continuous_const.div (continuous_const.add ((continuous_id'.sub continuous_const).pow 2))
      (fun x ↦ by change 1 + (x-c)^2 ≠ 0; positivity)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_of_le v]
  apply (intervalIntegral.integral_mono_on v q.norm i p).trans
  have d (x : ℝ) : HasDerivAt (fun t ↦ s * Real.arctan (t-c)) (s / (1+(x-c)^2)) x := by
    have e := ((Real.hasDerivAt_arctan (x-c)).comp x ((hasDerivAt_id' x).sub_const c)).const_mul s
    simpa only [comp_def,mul_one,← mul_div_assoc] using e
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ d x) i]
  rw [← mul_sub,mul_comm π]
  apply mul_le_mul_of_nonneg_left _ m
  linarith [Real.arctan_lt_pi_div_two (b-c),Real.neg_pi_div_two_lt_arctan (a-c)]

end
end MandelbrotArea.AnalyticSum
