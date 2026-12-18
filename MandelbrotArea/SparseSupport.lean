module

public import MandelbrotArea.SeriesWindow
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
# Summable coefficients with a gap above zero

If a nonzero coefficient at index j has size at least 1/j, then
absolute convergence forces the number of occupied indices below
any fixed multiple of n to be sublinear in n.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Fabry
noncomputable section

variable {ξ z a : ℂ} {s : Finset ℕ} {ε δ r h B M R : ℝ} {n j C : ℕ}
variable {f : ℂ → ℂ} {b : ℕ → ℂ} {L : ℕ} {u : ℝ}

@[expose] public def Discrete (b : ℕ → ℂ) : Prop :=
  ∀ i, b i ≠ 0 → 1 ≤ (i:ℝ)*‖b i‖

public lemma Discrete.count (d : Discrete b) (v : ∀ i ∈ s, i ≤ L ∧ b i ≠ 0) :
    (s.card:ℝ) ≤ L * ∑ i ∈ s, ‖b i‖ := by
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq (show (s.card:ℝ) = ∑ _i ∈ s, (1:ℝ) by simp)) ?_
  exact Finset.sum_le_sum fun i hi ↦ (d i (v i hi).2).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (v i hi).1) (norm_nonneg _))

public theorem sparse (t : Summable (fun j ↦ ‖b j‖)) (d : Discrete b)
    (p : 0 < δ) (c : 0 < C) :
    ∀ᶠ n in atTop, ((neighbors b n (C*n)).card:ℝ) ≤ δ*n := by
  have y : 0 < (C:ℝ) := by exact_mod_cast c
  obtain ⟨u,v⟩ := (t.hasSum.eventually
    (lt_mem_nhds (sub_lt_self (∑' j, ‖b j‖) (show 0 < δ/(2*C) by positivity)))).exists
  obtain ⟨N,e⟩ := exists_nat_gt ((u.card:ℝ)/(δ/2))
  filter_upwards [eventually_ge_atTop N] with n hn
  let s := neighbors b n (C*n)
  have g : (u.card:ℝ) ≤ δ/2*n := by
    rw [mul_comm,← div_le_iff₀ (by positivity)]
    exact e.le.trans (by exact_mod_cast hn)
  have w := t.sum_le_tsum (u ∪ (s \ u)) (fun i _ ↦ norm_nonneg _)
  rw [Finset.sum_union (Finset.disjoint_sdiff)] at w
  have f : (∑ i ∈ s \ u, ‖b i‖) ≤ δ/(2*C) := by linarith
  have k := d.count (s:=s \ u) (L:=C*n) (fun i hi ↦
    (mem_neighbors.mp (Finset.mem_sdiff.mp hi).1).2)
  have l := k.trans (mul_le_mul_of_nonneg_left f (by positivity))
  push_cast at l
  rw [show (C:ℝ)*n*(δ/(2*C)) = δ/2*n by field_simp] at l
  have z : s.card ≤ u.card + (s \ u).card :=
    (Finset.card_le_card (show s ⊆ u ∪ (s \ u) from fun j hj ↦
      Finset.mem_union.mpr (or_iff_not_imp_left.mpr fun t ↦ Finset.mem_sdiff.mpr ⟨hj,t⟩))).trans
      (Finset.card_union_le _ _)
  change (s.card:ℝ) ≤ _
  have b₁ : (s.card:ℝ) ≤ u.card + ((s \ u).card:ℝ) := by exact_mod_cast z
  linarith

end
end MandelbrotArea.Fabry
