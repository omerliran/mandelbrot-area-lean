module

public import MandelbrotArea.DiskPropagation
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Bounding the cost of eliminating sparse coefficients

Split the distances to a selected index into the two directions.
On each side the distances are distinct positive integers. Their
product dominates a factorial.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Fabry
noncomputable section

variable {ξ z a : ℂ} {s : Finset ℕ} {ε δ r h B M R : ℝ} {n j C : ℕ}

public lemma factorial_bound (s : Finset ℕ) (h : 0 ∉ s) :
    s.card.factorial ≤ ∏ i ∈ s, i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|e
    · simp [e]
    let m := s.max' e
    have g : m ∈ s := s.max'_mem e
    have l : s.card ≤ m := by
      have t : s ⊆ Finset.Icc 1 m := by
        intro i hi
        have u : i ≠ 0 := fun y ↦ h (y ▸ hi)
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero u,s.le_max' i hi⟩
      simpa using Finset.card_le_card t
    have y := ih (s.erase m) (Finset.erase_ssubset g)
      (fun q ↦ h (Finset.mem_of_mem_erase q))
    have p : (s.erase m).card+1 = s.card := by
      rw [Finset.card_erase_of_mem g,Nat.sub_add_cancel (Finset.card_pos.mpr e)]
    calc
      _ = ((s.erase m).card+1).factorial := by rw [p]
      _ = s.card * (s.erase m).card.factorial := by rw [Nat.factorial_succ,p]
      _ ≤ m * ∏ i ∈ s.erase m, i := Nat.mul_le_mul l y
      _ = _ := Finset.mul_prod_erase s (fun i ↦ i) g

public lemma prod_ratio (p : 0 ≤ B) (t : Finset ℕ) (f : ℕ → ℕ)
    (u : ∀ j ∈ t, 0 < f j) (v : InjOn f (t : Set ℕ)) :
    (∏ j ∈ t, B/(f j:ℝ)) ≤ Real.exp B := by
  have b : 0 ∉ t.image f := by
    intro e
    obtain ⟨i,hi,m⟩ := Finset.mem_image.mp e
    exact (u _ hi).ne' m
  have g := factorial_bound _ b
  rw [Finset.prod_image v,Finset.card_image_of_injOn v] at g
  rw [Finset.prod_div_distrib,Finset.prod_const]
  refine le_trans ?_ (Real.pow_div_factorial_le_exp _ p t.card)
  exact div_le_div_of_nonneg_left (by positivity)
    (by exact_mod_cast Nat.factorial_pos t.card) (by exact_mod_cast g)

public lemma two_sides (p : 0 ≤ B) (e : n ∉ s) :
    (∏ j ∈ s, B/|(j:ℝ)-n|) ≤ Real.exp (2*B) := by
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun i ↦ i < n),two_mul,Real.exp_add]
  apply mul_le_mul _ _ (Finset.prod_nonneg (fun _ _ ↦ by positivity)) (Real.exp_pos _).le
  · have g := prod_ratio p (s.filter (· < n)) (fun j ↦ n-j)
      (fun j hj ↦ Nat.sub_pos_of_lt (Finset.mem_filter.mp hj).2)
      (fun i hi j hj y ↦ by
        have := (Finset.mem_filter.mp hi).2
        have := (Finset.mem_filter.mp hj).2
        dsimp at y; omega)
    refine le_trans (le_of_eq (Finset.prod_congr rfl ?_)) g
    intro i hi
    have t := (Finset.mem_filter.mp hi).2
    rw [Nat.cast_sub t.le,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast t.le))]
  · have l (j) (m : j ∈ s.filter (fun i ↦ ¬ i < n)) : n < j := by
      obtain ⟨u,v⟩ := Finset.mem_filter.mp m
      have w : j ≠ n := fun t ↦ e (t ▸ u)
      omega
    have g := prod_ratio p (s.filter (fun i ↦ ¬ i < n)) (fun j ↦ j-n)
      (fun j hj ↦ Nat.sub_pos_of_lt (l j hj))
      (fun i hi j hj y ↦ by
        have := l i hi
        have := l j hj
        dsimp at y; omega)
    refine le_trans (le_of_eq (Finset.prod_congr rfl ?_)) g
    intro i hi
    have t := l i hi
    rw [Nat.cast_sub t.le,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast t.le))]

end
end MandelbrotArea.Fabry
