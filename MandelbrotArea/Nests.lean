module

public import MandelbrotArea.WindowCenters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Infinite nests with freely prescribed block lengths

The choices at all levels are quantified over. The limit is obtained
by compactness. It satisfies the original center-counting inequality.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

public structure Nest where
  W : ℕ → Window
  move : (j : ℕ) → Step (W j)
  link : ∀ j, (move j).child = W (j+1)

namespace Nest

public theorem build {W : Window} (g : W.Good) {b : ℕ → ℕ} (l : ∀ j, 64 ≤ b j) :
    ∃ T : Nest, T.W 0 = W ∧ ∀ j, (T.move j).m = b j := by
  let G := {V : Window // V.Good}
  have ex (j : ℕ) (V : G) : ∃ A : Step V.val, A.m = b j := V.property.step (l j)
  choose a ha using ex
  let seq : ℕ → G := Nat.rec (motive := fun _ ↦ G) ⟨W,g⟩
    (fun j V ↦ ⟨(a j V).child,(a j V).good_child⟩)
  exact ⟨⟨fun j ↦ (seq j).val,fun j ↦ a j (seq j),fun _ ↦ rfl⟩,rfl,fun j ↦ ha j (seq j)⟩

variable (T : Nest)
@[expose] public def set := ⋂ j, (T.W j).box

public lemma good (j : ℕ) : (T.W j).Good := (T.move j).good

public lemma nested (j : ℕ) : (T.W (j+1)).box ⊆ (T.W j).box := by
  rw [← T.link]
  exact (T.move j).nested

public lemma increasing : StrictMono (fun j ↦ (T.W j).q) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    rw [← T.link]
    exact (T.move j).longer

public lemma divides {j k : ℕ} (h : j ≤ k) : (T.W j).q ∣ (T.W k).q := by
  induction k,h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ k h ih =>
    rw [← T.link]
    exact ih.trans (dvd_mul_right (T.W k).q ((T.move k).m+2))

public theorem nonempty : T.set.Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ T.nested
    (fun i ↦ ⟨_,(T.W i).mem_box⟩) ((T.W 0).compact_box) (fun i ↦ (T.W i).compact_box.isClosed)

public lemma shrink : Tendsto (fun j ↦ ‖(T.W j).t‖) atTop (𝓝 0) := by
  have h (j : ℕ) : ‖(T.W j).t‖ ≤ (1/2:ℝ)^j * ‖(T.W 0).t‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← T.link,pow_succ',mul_assoc]
      exact (T.move j).smaller.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const ‖(T.W 0).t‖
  rw [zero_mul] at t
  exact squeeze_zero (fun _ ↦ norm_nonneg _) h t

variable {T} {c : ℂ}

public lemma box_mem (h : c ∈ T.set) (j : ℕ) : c ∈ (T.W j).box := mem_iInter.mp h j

public theorem centers_limit (h : c ∈ T.set) : Tendsto (fun j ↦ (T.W j).a) atTop (𝓝 c) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have t := T.shrink.const_mul 3
  rw [mul_zero] at t
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun j ↦ (dist_comm _ _).trans_le ((T.W j).mem_scale (box_mem h j))) t

public theorem unique {d : ℂ} (h : c ∈ T.set) (k : d ∈ T.set) : c = d :=
  tendsto_nhds_unique (centers_limit h) (centers_limit k)

public theorem exact_periods (T : Nest) :
    StrictMono (fun j ↦ period (T.good j).component) := by
  simp_rw [Window.Good.period_eq]
  exact T.increasing

public theorem ample (h : c ∈ T.set) : Ample c := by
  refine ample_of_scores (fun j ↦ (T.good j).component)
    (fun _ _ e ↦ T.exact_periods.injective (congrArg period e)) (by norm_num : (0:ℝ) < 40) ?_
  intro j
  exact ((T.good j).score_bound (box_mem h j)).trans
    (le_mul_of_one_le_right (by norm_num) (by simp))

public theorem mem_M (h : c ∈ T.set) : c ∈ M := by
  have cl : IsClosed M := by rw [M_eq_multibrot]; exact isCompact_multibrot.isClosed
  exact cl.mem_of_tendsto (centers_limit h) (Eventually.of_forall fun j ↦
    all_subset (centers_subset (T.good j).center.property))

public theorem exceptional_mem (h : c ∈ T.set) : c ∈ exceptional := by
  refine ⟨mem_M h,fun a ↦ ?_⟩
  obtain ⟨q,hq⟩ := mem_iUnion.mp a
  obtain ⟨j,hj,k⟩ := ((T.increasing.tendsto_atTop.eventually (eventually_gt_atTop q)).and
    ((centers_limit h).eventually ((isOpen_test q).eventually_mem hq))).exists
  have hc := period_spec (T.good j).component (center_mem (T.good j).center)
  rw [(T.good j).period_eq] at hc
  exact (mem_layer.mp hc).2 _ hj k

public theorem null : volume {c : ℂ | ∃ T : Nest, c ∈ T.set} = 0 := by
  refine measure_mono_null ?_ ample_null
  rintro c ⟨T,h⟩
  exact ⟨mem_M h,ample h⟩

end Nest

end
end MandelbrotArea.Periods.Renorm
