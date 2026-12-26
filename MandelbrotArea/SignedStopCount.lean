module

public import MandelbrotArea.SignedStopBasic

/-!
# Counting the signs over each stopped word
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M Z : Set ℂ} {D : ℂ → Set ℂ} {d : ℕ}

public theorem signedRecords_count (k : Z.Finite)
    (g : ∀ a ∈ M, (D a ∩ Z).ncard ≤ d) (h b₁ : ℕ) (T : Finset (List C(I,ℂ))) :
    let L := signedRecords M Z D h b₁ T
    L.Finite ∧ L.ncard ≤ T.card * 2 ^ (d * (h+1)) := by
  let L := signedRecords M Z D h b₁ T
  have fin : L.Finite := (T.finite_toSet.prod k.powerset).subset fun c m =>
    ⟨m.1,m.2.2.2.2.trans (railTests_sub Z D _)⟩
  refine ⟨fin,?_⟩
  let fiber (ξ : List C(I,ℂ)) := {c ∈ L | c.1 = ξ}
  have all : L = ⋃ ξ ∈ T, fiber ξ := by
    ext c
    exact ⟨fun m => mem_iUnion₂.mpr ⟨_,m.1,m,rfl⟩,
      fun m => by obtain ⟨_,_,w⟩ := mem_iUnion₂.mp m; exact w.1⟩
  have count (ξ : List C(I,ℂ)) : (fiber ξ).ncard ≤ 2 ^ (d * (h+1)) := by
    rcases (fiber ξ).eq_empty_or_nonempty with empty | ⟨c,hc,rfl⟩
    · simp [empty]
    have t : (stopTests Z D c.1).Finite := k.subset (railTests_sub Z D _)
    have size : (𝒫 (stopTests Z D c.1)).ncard ≤ 2 ^ (d * (h+1)) := by
      rw [← hc.2.2.1]
      exact railSigns_bound k (fun a u => g a (hc.2.2.2.1 u))
    refine (ncard_le_ncard_of_injOn Prod.snd ?_ ?_ t.powerset).trans size
    · intro v hv
      rw [← hv.2]
      exact hv.1.2.2.2.2
    intro v hv w hw eq
    exact Prod.ext (hv.2.trans hw.2.symm) eq
  calc
    L.ncard = (⋃ ξ ∈ T, fiber ξ).ncard := congrArg Set.ncard all
    _ ≤ ∑ ξ ∈ T, (fiber ξ).ncard := T.apply_union_le_sum (by simp) (ncard_union_le _ _)
    _ ≤ ∑ _ξ ∈ T, 2 ^ (d * (h+1)) := Finset.sum_le_sum (fun ξ _ => count ξ)
    _ = T.card * 2 ^ (d * (h+1)) := by rw [Finset.sum_const, smul_eq_mul]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
