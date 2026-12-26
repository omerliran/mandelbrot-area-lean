module

public import MandelbrotArea.SimpleSaturation
public import MandelbrotArea.ExpansionDomain
import MandelbrotArea.RescaleClusterCut
import Mathlib.Tactic.NormNum

/-!
# A connected set avoiding the closed postcritical set

Only the central part of the closed postcritical set can meet the
closed neighborhood. Its complement is preconnected by fullness.
Trimming along the frontier retains the periodic point and the frontier.
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section

open Envelope Julia

private lemma post_groups {c : ℂ} {d : ℕ} {E : ℕ → Set ℂ} (e : Cycle c d E) :
    closure (Expansion.post c) ⊆ orbitSet c ∧ orbitSet c ⊆ ⋃ i : Fin d, E i.val := by
  constructor
  · apply closure_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i+1,zero_start _ _⟩
  · have k : IsCompact (⋃ i : Fin d, E i.val) := isCompact_iUnion fun i ↦ e.compact _ i.isLt
    refine closure_minimal ?_ k.isClosed
    rintro _ ⟨i,rfl⟩
    exact mem_iUnion.mpr ⟨⟨i%d,Nat.mod_lt _ e.pos⟩,e.critical_at i⟩

/-- A periodic point of the central group and the entire frontier lie
in one preconnected subset of the closed neighborhood off the postcritical set. -/
public theorem bridge {c p : ℂ} {d : ℕ} {E : ℕ → Set ℂ} {W : Set ℂ}
    (h : InfiniteReturns c) (e : Cycle c d E) (m : p ∈ E 0) (f : (quad c)^[d] p = p)
    (sub : E 0 ⊆ W) (miss : ∀ j, 0 < j → j < d → Disjoint (closure W) (E j))
    (u : IsOpen W) (b : IsPreconnected (frontier W)) :
    ∃ P B : Set ℂ, Expansion.Region c P ∧ IsPreconnected B ∧ B ⊆ closure W \ P ∧
      p ∈ B ∧ frontier W ⊆ B := by
  let P := closure (Expansion.post c)
  obtain ⟨orb,groups⟩ := post_groups e
  have k : IsCompact P := (orbitSet_compact h).of_isClosed_subset isClosed_closure orb
  have inside : P ⊆ body c := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (groups (orb hz))
    exact e.subset _ i.isLt hi
  have region : Expansion.Region c P := by
    refine ⟨k.isClosed,Envelope.exterior k (full_in_body h k.isClosed inside),
      fun i ↦ subset_closure ⟨i,rfl⟩,?_⟩
    intro v
    have x : ‖(5:ℂ)‖ ≤ 2 := inside v 0
    norm_num at x
  have kp := k.inter_right (e.compact _ e.pos).isClosed
  have con := Envelope.exterior kp
    (full_in_body h kp.isClosed (inter_subset_left.trans inside))
  have edge : frontier W ⊆ (P ∩ E 0)ᶜ ∩ closure W := by
    intro z hz
    exact ⟨fun v ↦ hz.2 (u.interior_eq.symm ▸ sub v.2),hz.1⟩
  have conn := Visits.Rescaling.Span.ClusterPath.trim con isClosed_closure b edge
    (fun _ hz ↦ frontier_closure_subset hz.2)
  refine ⟨P,_,region,conn,?_,⟨fun v ↦ no_periodic h (orb v.1) e.pos f,
    subset_closure (sub m)⟩,edge⟩
  intro z hz
  refine ⟨hz.2,fun v ↦ ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (groups (orb v))
  rcases Nat.eq_zero_or_pos i.val with q | q
  · exact hz.1 ⟨v,q ▸ hi⟩
  exact disjoint_left.mp (miss _ q i.isLt) hz.2 hi

end
end MandelbrotArea.Periods.Renorm.Coverage
