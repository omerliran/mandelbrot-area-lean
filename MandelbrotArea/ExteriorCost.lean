module

public import MandelbrotArea.MultiplierArea
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite area costs on bounded sets

A nonnegative weighted sum of restricted areas can be used in the
pullback argument. All finiteness and additivity requirements are
local to the escape disk.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

/-- An additive cost inside the disk of radius four. -/
public structure Charge (V : Set ℂ → ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ V X
  mono : ∀ {X Y}, X ⊆ Y → Y ⊆ closedBall 0 4 → V X ≤ V Y
  add : ∀ {X Y}, Disjoint X Y → MeasurableSet Y →
    X ∪ Y ⊆ closedBall 0 4 → V (X ∪ Y) = V X + V Y

namespace Charge
variable {V W : Set ℂ → ℝ} {X Y S : Set ℂ} {k : ℝ}

public lemma ordinary : Charge (fun X ↦ volume.real X) :=
  ⟨fun _ ↦ measureReal_nonneg,fun h m ↦ measureReal_mono h
      (measure_ne_top_of_subset m measure_closedBall_lt_top.ne),fun h e m ↦
      measureReal_union h e
        (measure_ne_top_of_subset (subset_union_left.trans m) measure_closedBall_lt_top.ne)
        (measure_ne_top_of_subset (subset_union_right.trans m) measure_closedBall_lt_top.ne)⟩

public lemma scale (v : Charge V) (p : 0 ≤ k) : Charge (fun X ↦ k*V X) := by
  refine ⟨fun _ ↦ mul_nonneg p (v.nonneg _),
    fun l m ↦ mul_le_mul_of_nonneg_left (v.mono l m) p,fun h e m ↦ ?_⟩
  rw [v.add h e m,mul_add]

public lemma plus (v : Charge V) (w : Charge W) : Charge (fun X ↦ V X + W X) := by
  refine ⟨fun _ ↦ add_nonneg (v.nonneg _) (w.nonneg _),
    fun l m ↦ add_le_add (v.mono l m) (w.mono l m),fun h e m ↦ ?_⟩
  rw [v.add h e m,w.add h e m]
  ring

public lemma restrict (v : Charge V) (s : MeasurableSet S) :
    Charge (fun X ↦ V (X ∩ S)) := by
  refine ⟨fun _ ↦ v.nonneg _,fun h m ↦ v.mono (inter_subset_inter_left _ h)
    (inter_subset_left.trans m),fun h e m ↦ ?_⟩
  rw [union_inter_distrib_right]
  exact v.add (h.mono inter_subset_left inter_subset_left) (e.inter s)
    (by rw [← union_inter_distrib_right]; exact inter_subset_left.trans m)

public lemma finite {E : ℕ → Set ℂ} (v : Charge V)
    (d : Pairwise (Disjoint on E)) (m : ∀ i, MeasurableSet (E i))
    (b : ∀ i, E i ⊆ closedBall 0 4) (n : ℕ) :
    ∑ i ∈ Finset.range n, V (E i) ≤ V (closedBall 0 4) := by
  let U (j : ℕ) := ⋃ i ∈ Finset.range j, E i
  have h (j : ℕ) : U j ⊆ closedBall 0 4 := iUnion₂_subset fun i _ ↦ b i
  suffices ∑ i ∈ Finset.range n, V (E i) ≤ V (U n) from this.trans (v.mono (h n) Subset.rfl)
  induction n with
  | zero => simpa using v.nonneg (U 0)
  | succ n ih =>
    have e : U (n+1) = U n ∪ E n := by
      unfold U
      rw [Finset.range_add_one]
      simp [union_comm]
    have l : Disjoint (U n) (E n) := disjoint_iUnion_left.mpr fun i ↦
      disjoint_iUnion_left.mpr fun a ↦ d (Finset.mem_range.mp a).ne
    rw [Finset.sum_range_succ,e,v.add l (m _) (e ▸ h _)]
    exact add_le_add_left ih _

end Charge

end
end MandelbrotArea.Periods
