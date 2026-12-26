module

public import Mathlib.Analysis.Complex.Basic
import MandelbrotArea.StringCount
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Cubic tails of separated points

Disjoint half-unit disks give a quadratic count. Starting each dyadic
shell at the smallest remaining modulus skips empty shells and makes
the geometric summation a finite induction.
-/

open Metric
open scoped Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {I : Finset ℕ} {e : ℕ → ℂ} {R : ℝ}

private lemma disk_bound (h : 0 < R)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ dist (e i) (e j))
    (inside : ∀ i ∈ I, ‖e i‖ ≤ R) : (I.card : ℝ) ≤ (2*R+1)^2 := by
  have area := Rigidity.Moving.radii_area (I:=I) (X:=e) (u:=fun _ ↦ 1/2)
    (show 0 ≤ R+1/2 by positivity) (fun _ _ ↦ by norm_num)
    (fun i hi ↦ add_le_add_left (inside i hi) _) (by
      intro i hi j hj lt
      apply Set.disjoint_left.mpr
      intro z a b
      linarith only [mem_ball.mp a,mem_ball.mp b,dist_triangle_left (e i) (e j) z,
        sep i hi j hj lt.ne])
  rw [Finset.sum_const,nsmul_eq_mul] at area
  linarith only [area]

/-- A disk of fixed radius contains a bounded number of unit-separated points. -/
public theorem disk_count (R : ℝ) (h : 0 < R) :
    ∃ N : ℕ, ∀ (I : Finset ℕ) (e : ℕ → ℂ),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ dist (e i) (e j)) →
      (∀ i ∈ I, ‖e i‖ ≤ R) → I.card ≤ N := by
  obtain ⟨N,bound⟩ := exists_nat_gt ((2*R+1)^2)
  exact ⟨N,fun _ _ sep inside ↦ Nat.cast_le.mp ((disk_bound h sep inside).trans bound.le)⟩

private lemma shell (h : 1 ≤ R)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ dist (e i) (e j))
    (low : ∀ i ∈ I, R ≤ ‖e i‖) (high : ∀ i ∈ I, ‖e i‖ ≤ 2*R) :
    (∑ i ∈ I, 1 / ‖e i‖^3) ≤ 25/R := by
  have p := zero_lt_one.trans_le h
  have card : (I.card : ℝ) ≤ (5*R)^2 :=
    (disk_bound (by positivity) sep high).trans
      (pow_le_pow_left₀ (by positivity) (by linarith only [h]) _)
  calc
    _ ≤ ∑ _i ∈ I, 1 / R^3 := Finset.sum_le_sum fun i hi ↦
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ p.le (low i hi) _)
    _ = I.card * (1 / R^3) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (5*R)^2 * (1 / R^3) := mul_le_mul_of_nonneg_right card (by positivity)
    _ = _ := by field_simp; norm_num

/-- The inverse-cube sum outside radius R is at most 50/R, uniformly
in the number and locations of the separated points. -/
public theorem tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℕ) (e : ℕ → ℂ),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ dist (e i) (e j)) →
      ∀ R : ℝ, 1 ≤ R → (∀ i ∈ I, R ≤ ‖e i‖) → (∑ i ∈ I, 1 / ‖e i‖^3) ≤ C/R := by
  refine ⟨50,by norm_num,?_⟩
  intro I e sep R h low
  induction I using Finset.strongInductionOn generalizing R with
  | _ I ih =>
    have p := zero_lt_one.trans_le h
    rcases I.eq_empty_or_nonempty with rfl|ne
    · rw [Finset.sum_empty]
      positivity
    obtain ⟨k,hk,m⟩ := I.exists_min_image (fun i ↦ ‖e i‖) ne
    let r := ‖e k‖
    have b : R ≤ r := low k hk
    have q := p.trans_le b
    let P := fun i ↦ ‖e i‖ ≤ 2*r
    let J := I.filter fun i ↦ ¬ P i
    have sub : J ⊂ I := ⟨Finset.filter_subset _ _,fun a ↦
      (Finset.mem_filter.mp (a hk)).2 (show r ≤ 2*r by linarith only [q])⟩
    have far := ih J sub (fun i x j y ↦ sep i (sub.1 x) j (sub.1 y))
      (2*r) (show 1 ≤ 2*r by linarith only [h,b])
      (fun _ x ↦ le_of_not_ge (Finset.mem_filter.mp x).2)
    have near := shell (I:=I.filter P) (h.trans b)
      (fun i x j y ↦ sep i (Finset.mem_filter.mp x).1 j (Finset.mem_filter.mp y).1)
      (fun i x ↦ m i (Finset.mem_filter.mp x).1) (fun _ x ↦ (Finset.mem_filter.mp x).2)
    rw [← Finset.sum_filter_add_sum_filter_not I P]
    apply (add_le_add near far).trans
    rw [show 25/r + 50/(2*r) = 50/r by field_simp; norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) p b

end
end MandelbrotArea.Periods.Stationary
