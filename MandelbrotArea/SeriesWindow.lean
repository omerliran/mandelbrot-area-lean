module

public import MandelbrotArea.SparsePropagation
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
# From an analytic continuation to finite approximations

On a small disk about a unit point both the analytic continuation
and the error after truncation can be bounded by the same constant,
with the latter retaining a power of the distance from zero.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Fabry
noncomputable section

variable {ξ z a : ℂ} {s : Finset ℕ} {ε δ r h B M R : ℝ} {n j C : ℕ}
variable {f : ℂ → ℂ} {b : ℕ → ℂ} {L : ℕ} {u : ℝ}

@[expose] public def series (b : ℕ → ℂ) (z : ℂ) := ∑' i, b i * z^i

@[expose] public def Through (f : ℂ → ℂ) (ξ : ℂ) :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g ξ ∧ ∀ᶠ z in 𝓝 ξ, ‖z‖ < 1 → g z = f z

open scoped Classical in
@[expose] public def neighbors (b : ℕ → ℂ) (n L : ℕ) :=
  ((Finset.range (L+1)).erase n).filter (fun j ↦ b j ≠ 0)

public lemma mem_neighbors :
    j ∈ neighbors b n L ↔ j ≠ n ∧ j ≤ L ∧ b j ≠ 0 := by
  classical
  simp only [neighbors,Finset.mem_filter,Finset.mem_erase,Finset.mem_range,
    Nat.lt_succ_iff,and_assoc]

public lemma prefix_eq (b : ℕ → ℂ) (v : n ≤ L) (z : ℂ) :
    block b n (neighbors b n L) z = ∑ i ∈ Finset.range (L+1), b i * z^i := by
  have p : n ∈ Finset.range (L+1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ p,block]
  congr 1
  exact Finset.sum_subset (fun j hj ↦ Finset.mem_erase.mpr
    ⟨(mem_neighbors.mp hj).1,Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_neighbors.mp hj).2.1)⟩)
    (fun i hi e ↦ by
      obtain ⟨t,u⟩ := Finset.mem_erase.mp hi
      rw [show b i = 0 by
        by_contra y
        exact e (mem_neighbors.mpr ⟨t,Nat.le_of_lt_succ (Finset.mem_range.mp u),y⟩),zero_mul])

public lemma approx_tail (b : ℕ → ℂ) (h : Summable (fun j ↦ ‖b j‖))
    (v : n ≤ L) (m : ‖z‖ < 1) :
    ‖series b z - block b n (neighbors b n L) z‖ ≤ (∑' j, ‖b j‖) * ‖z‖^L := by
  let s := Finset.range (L+1)
  let t := (s : Set ℕ)ᶜ
  have u : Summable (fun j ↦ b j * z^j) := h.of_norm_bounded (fun i ↦ by
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) m.le))
  rw [series,prefix_eq b v,← u.sum_add_tsum_compl (s:=s),add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm ((u.subtype t).norm)).trans ?_
  have y := h.subtype t
  have e := y.mul_right (‖z‖^L)
  refine (((u.subtype t).norm).tsum_le_tsum ?_ e).trans ?_
  · intro i
    change ‖b i.val * z^i.val‖ ≤ ‖b i.val‖ * ‖z‖^L
    rw [norm_mul,norm_pow]
    have d : i.val ∉ Finset.range (L+1) := i.property
    rw [Finset.mem_range] at d
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) m.le (by omega))
      (norm_nonneg _)
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (Summable.tsum_subtype_le _ t (fun _ ↦ norm_nonneg _) h) (by positivity)

public theorem window (v : Through (series b) ξ) (t : Summable (fun j ↦ ‖b j‖)) :
    ∃ h M : ℝ, 0 < h ∧ 13*h ≤ 1 ∧ 0 < M ∧ (∀ i, ‖b i‖ ≤ M) ∧
      ∃ g : ℂ → ℂ, ∀ n L : ℕ, n ≤ L → ∀ r : ℝ, r ≤ 14*h →
        Approx g ξ r M L b n (neighbors b n L) := by
  obtain ⟨g,h,a⟩ := v
  let M := max (‖g ξ‖+1) (∑' j, ‖b j‖)
  have q : ‖g ξ‖ < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have u : (∑' j, ‖b j‖) ≤ M := le_max_right _ _
  have d := (h.eventually_analyticAt.and a).and
    (h.continuousAt.norm.eventually (gt_mem_nhds q))
  obtain ⟨R,p,s⟩ := Metric.mem_nhds_iff.mp d
  let y := min R 1 / 14
  have o := (norm_nonneg _).trans_lt q
  refine ⟨y,M,by unfold y; positivity,by unfold y; linarith [min_le_right R (1:ℝ)],
    o,fun i ↦ (t.le_tsum i (fun _ _ ↦ norm_nonneg _)).trans u,g,fun n L l r w ↦ ?_⟩
  have e : ball ξ r ⊆ ball ξ R := ball_subset_ball
    (by unfold y at w; linarith [min_le_left R (1:ℝ)])
  refine ⟨o.le,fun z m ↦ (s (e m)).1.1,fun z m ↦ (s (e m)).2.le,fun z m k ↦ ?_⟩
  rw [(s (e m)).1.2 k]
  exact (approx_tail b t l k).trans (mul_le_mul_of_nonneg_right u (by positivity))

end
end MandelbrotArea.Fabry
