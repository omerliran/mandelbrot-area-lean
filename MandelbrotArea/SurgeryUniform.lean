module

public import MandelbrotArea.SurgeryCopies
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Every fixed return tower has records with one absolute bound
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Tower

open Envelope

variable {q : ℕ} {W : Set ℂ}

/-- Return copies force recurrent near-minima. The estimate works
separately for each nonnegative scalar sequence of interest. -/
public lemma recurring_record (X : ℕ → ℝ) (p : ∀ n, 0 ≤ X n) (b : 1 ≤ B)
    (v : ∀ i, ∃ᶠ n in atTop, X n ≤ B*X i) :
    ∃ᶠ n in atTop, ∀ i ≤ n, X n ≤ B*X i := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨m,_,t⟩ := (Finset.range (N+1)).exists_min_image X
    ⟨N,Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  obtain ⟨n,l,v⟩ := frequently_atTop.mp (v m) N
  obtain ⟨j,k,h⟩ := (Finset.Icc N n).exists_min_image X ⟨n,Finset.mem_Icc.mpr ⟨l,le_rfl⟩⟩
  refine ⟨j,(Finset.mem_Icc.mp k).1,fun i w ↦ ?_⟩
  rcases le_total i N with a|a
  · exact ((h n (Finset.mem_Icc.mpr ⟨l,le_rfl⟩)).trans v).trans
      (mul_le_mul_of_nonneg_left (t i (Finset.mem_range.mpr (by omega))) (zero_le_one.trans b))
  exact (h i (Finset.mem_Icc.mpr ⟨a,w.trans (Finset.mem_Icc.mp k).2⟩)).trans
    (le_mul_of_one_le_left (p i) b)

public theorem translated :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c q U W}, InfiniteReturns c → Level c q U W →
      ∀ j : ℕ, ∃ᶠ n in atTop, ‖dyn c (n*q+j)‖ ≤ B*‖dyn c j‖ := by
  obtain ⟨K,p,h⟩ := copies
  refine ⟨max 1 (2*K),le_max_left _ _,fun {c q U W} u a j ↦ ?_⟩
  refine (h u a 1 one_pos j).mono ?_
  rintro n ⟨_,l,d⟩
  have t := d j le_rfl
  have v := norm_le_norm_sub_add (dyn c (j+n*q)/dyn c (n*q)) (dyn c j)
  rw [← dist_eq_norm,norm_div] at v
  have g : ‖dyn c (j+n*q)‖/‖dyn c (n*q)‖ ≤ 2*‖dyn c j‖ := by linarith
  rw [add_comm]
  calc
    _ ≤ 2*‖dyn c j‖ * ‖dyn c (n*q)‖ := (div_le_iff₀ (norm_pos_iff.mpr (u.nonzero _))).mp g
    _ ≤ 2*‖dyn c j‖ * K := mul_le_mul_of_nonneg_left l.le (by positivity)
    _ = 2*K*‖dyn c j‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

public theorem uniform_records :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c q U W}, InfiniteReturns c → Level c q U W →
      ∀ r : ℕ, ∃ᶠ n in atTop, ∀ i ≤ n, ‖tail (n*q+r) (i*q+r) c‖ ≤ B := by
  obtain ⟨B,b,h⟩ := translated
  refine ⟨B,b,fun {c q U W} u a r ↦ ?_⟩
  have t : ∃ᶠ n in atTop, ∀ i ≤ n, ‖dyn c (n*q+r)‖ ≤ B*‖dyn c (i*q+r)‖ := by
    refine recurring_record (fun n ↦ ‖dyn c (n*q+r)‖) (fun _ ↦ norm_nonneg _) b ?_
    intro i
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n,l,g⟩ := frequently_atTop.mp (h u a (i*q+r)) N
    exact ⟨n+i,by omega,by rw [add_mul,add_assoc]; exact g⟩
  refine t.mono fun n k i l ↦ ?_
  have v := k i l
  rw [tail_eq (Nat.add_le_add_right (Nat.mul_le_mul_right q l) r) c,norm_mul,mul_comm] at v
  exact le_of_mul_le_mul_right v (norm_pos_iff.mpr (u.nonzero _))

/-- A single constant, independent of the parameter, the return period
and the width of the chosen gate, works at arbitrarily late times. -/
public theorem uniform_frames :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c q U W δ}, InfiniteReturns c → Level c q U W →
      Gate c q U δ → ∃ᶠ m in atTop, Frame c q U δ c m B := by
  obtain ⟨B,b,h⟩ := uniform_records
  refine ⟨B,b,fun {c q U W δ} u a buf ↦ (h u a 0).mono fun m t ↦ ?_⟩
  refine ⟨mem_ball_self buf.pos,fun i _ ↦ ?_,?_⟩
  · exact mem_thickening_iff.mpr ⟨_,a.multiple i,by rw [point,dist_self]; exact buf.pos⟩
  simpa only [Nat.add_zero] using t

end Tower

end
end MandelbrotArea.Periods.Surgery
