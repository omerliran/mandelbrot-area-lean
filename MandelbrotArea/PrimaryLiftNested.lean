module

public import MandelbrotArea.PrimaryLiftBasic
import MandelbrotArea.DiskSystemCompact
import MandelbrotArea.DiskSystemNest
import Mathlib.Topology.Compactness.Compact

/-!
# Compact cores and their nested neighborhoods
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m i : ℕ} {c : ℂ} {s : ℝ} {ψ φ : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ} {W : Set ℂ}

public lemma Tower.core_compact (h : Tower b m c ψ φ s G) (p : i ≤ m) :
    IsCompact (core m c ψ φ s G i) := by
  have cp := h.legs.piece_compact (h.full.weak 0) h.slice p
  exact (cp 0).of_isClosed_subset (isClosed_iInter fun j ↦ (cp j).isClosed) (iInter_subset _ 0)

public lemma Tower.inside (h : Tower b m c ψ φ s G) (p : i ≤ m) (j : ℕ) :
    core m c ψ φ s G i ⊆ interior (piece m c ψ φ s G i j) :=
  (iInter_subset _ (j+1)).trans (h.legs.piece_next (h.full.weak 0) h.slice p j)

/-- Every open neighborhood of the core contains all sufficiently deep pieces. -/
public lemma Tower.near (h : Tower b m c ψ φ s G) (p : i ≤ m) (o : IsOpen W)
    (q : core m c ψ φ s G i ⊆ W) :
    ∀ᶠ j in atTop, piece m c ψ φ s G i j ⊆ W := by
  have cp := h.legs.piece_compact (h.full.weak 0) h.slice p
  have anti := (h.full.weak 0).piece_anti h.slice G i
  have disj : Disjoint (piece m c ψ φ s G i 0 ∩ Wᶜ) (core m c ψ φ s G i) :=
    Set.disjoint_left.mpr fun _ hz hcore ↦ hz.2 (q hcore)
  obtain ⟨j, hj⟩ := ((cp 0).inter_right o.isClosed_compl).elim_directed_family_closed
    (piece m c ψ φ s G i) (fun k ↦ (cp k).isClosed) disj (directed_of_isDirected_le anti)
  filter_upwards [eventually_ge_atTop j] with k hk
  intro z hz
  by_contra miss
  exact Set.disjoint_left.mp hj ⟨anti (Nat.zero_le k) hz, miss⟩ (anti hk hz)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
