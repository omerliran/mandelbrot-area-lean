module

public import MandelbrotArea.DiskSystemInitial
import MandelbrotArea.BoundedLevels
import MandelbrotArea.SolidLevels
import Mathlib.Tactic.Choose

/-!
# An open neighborhood with disjoint intermediate images
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {U V K : Set ℂ} {c : ℂ} {f g : ℂ → ℂ}

private lemma apart_images (h : IsCompact K) (a : Continuous f) (b : Continuous g)
    (d : Disjoint (f '' K) (g '' K)) :
    ∃ W, IsOpen W ∧ K ⊆ W ∧ Disjoint (f '' W) (g '' W) := by
  obtain ⟨D,E,o,p,s,t,e⟩ := normal_separation (h.image a).isClosed (h.image b).isClosed d
  refine ⟨f ⁻¹' D ∩ g ⁻¹' E,(o.preimage a).inter (p.preimage b),
    subset_inter (image_subset_iff.mp s) (image_subset_iff.mp t),?_⟩
  exact e.mono (image_subset_iff.mpr inter_subset_left) (image_subset_iff.mpr inter_subset_right)

/-- A single open set around the little filled Julia set retains the
primitive disjointness for every pair of distinct residues. -/
public theorem primitive_apart (h : Primitive c (m+1) U V) :
    ∃ W, IsOpen W ∧ filled ((quad c)^[m+1]) U ⊆ W ∧ W ⊆ ball (0:ℂ) 5 ∧
      ∀ i j : ℕ, i < j → j ≤ m → Disjoint ((quad c)^[i] '' W) ((quad c)^[j] '' W) := by
  choose! D o s d using fun i j (p : i < j) (q : j ≤ m) =>
    apart_images h.compact (Envelope.entire c i).continuous (Envelope.entire c j).continuous
      (h.separate i j p (Nat.lt_succ_of_le q))
  let W := ⋂ j ∈ Finset.range (m+1), ⋂ i ∈ Finset.range j, D i j
  have op : IsOpen W := isOpen_biInter_finset fun j q => isOpen_biInter_finset fun i p =>
    o i j (Finset.mem_range.mp p) (Nat.le_of_lt_succ (Finset.mem_range.mp q))
  refine ⟨W ∩ ball 0 5,op.inter isOpen_ball,?_,inter_subset_right,?_⟩
  · intro z hz
    have b : ‖z‖ ≤ 2 := Tip.level_bound h.level hz 0
    refine ⟨mem_iInter₂.mpr fun j q => mem_iInter₂.mpr fun i p =>
      s i j (Finset.mem_range.mp p) (Nat.le_of_lt_succ (Finset.mem_range.mp q)) hz,
      mem_ball_zero_iff.mpr (b.trans_lt (by norm_num))⟩
  intro i j p q
  have u : W ∩ ball 0 5 ⊆ D i j := fun _ hz =>
    mem_iInter₂.mp (mem_iInter₂.mp hz.1 j (Finset.mem_range.mpr (Nat.lt_succ_of_le q)))
      i (Finset.mem_range.mpr p)
  exact (d i j p q).mono (image_mono u) (image_mono u)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
