module

public import MandelbrotArea.PrimaryLiftMarked
import MandelbrotArea.PrimaryLiftDisks
import MandelbrotArea.DiskSystemCompact
import MandelbrotArea.DiskSystemMarks
import MandelbrotArea.SimpleSeparate

/-!
# Labels of the primary pieces

The critical orbit marks lie in their own pieces at every depth.
A push supported in the initial central piece therefore closes the orbit
without changing its earlier transitions.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m i j : ℕ} {c : ℂ} {s : ℝ} {ψ φ : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {P : ℂ ≃ₜ ℂ}

public lemma Tower.marked (h : Tower b m c ψ φ s G) (p : i ≤ m) (j : ℕ) :
    (quad c)^[i] 0 ∈ interior (piece m c ψ φ s G i j) := by
  simpa only [zero_mul, zero_add] using
    h.legs.orbit (h.full.weak (0+1+j)) h.slice p (l := 0) (j := j) le_rfl

public lemma Tower.distinct (h : Tower b m c ψ φ s G) (p : i ≤ m) (q : j ≤ m)
    (e : (quad c)^[i] 0 = (quad c)^[j] 0) : i = j := by
  have u := interior_subset (h.marked p 0)
  have v := interior_subset (h.marked q 0)
  rw [e] at u
  rcases lt_trichotomy i j with t | t | t
  · exact (disjoint_left.mp (h.legs.piece_disjoint h.full.base t q s 0 0) u v).elim
  · exact t
  · exact (disjoint_left.mp (h.legs.piece_disjoint h.full.base t p s 0 0) v u).elim

public lemma Tower.central (h : Tower b m c ψ φ s G) (j : ℕ) :
    (quad c)^[m+1] 0 ∈ interior (piece m c ψ φ s G 0 j) := by
  simpa only [one_mul, add_zero] using
    h.legs.orbit (h.full.weak (1+1+j)) h.slice (Nat.zero_le m) (l := 1) (j := j) le_rfl

public lemma Tower.avoids (h : Tower b m c ψ φ s G) {z : ℂ}
    (q : z ∈ labels m c) (e : z ∈ piece m c ψ φ s G 0 0) : z = 0 := by
  obtain ⟨i,p,rfl⟩ := q
  rcases Nat.eq_zero_or_pos i with rfl | t
  · rfl
  exact (disjoint_left.mp (h.legs.piece_disjoint h.full.base t p s 0 0) e
    (interior_subset (h.marked p 0))).elim

public lemma Tower.cycle (h : Tower b m c ψ φ s G)
    (w : Push m c (interior (piece m c ψ φ s G 0 0)) P) (p : i ≤ m) :
    P (quad c ((quad c)^[i] 0)) = (quad c)^[(i+1)%(m+1)] 0 := by
  rw [← iterate_succ_apply' (quad c) i]
  rcases p.eq_or_lt with rfl | t
  · rw [Nat.mod_self]
    exact w.value
  rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ t)]
  obtain ⟨K,_,sub,fix⟩ := w.support
  apply fix
  intro mem
  have e := h.avoids ⟨i+1,t,rfl⟩ (interior_subset (sub mem))
  exact Nat.succ_ne_zero i (h.distinct t (Nat.zero_le m) e)

public lemma Tower.center_chart (h : Tower b m c ψ φ s G) :
    ∃ χ, DiskMap χ (interior (piece m c ψ φ s G 0 0)) ∧ χ 0 = 0 := by
  have d := h.round (Nat.zero_le m) 0
  have k := h.legs.piece_compact (h.full.weak 0) h.slice (Nat.zero_le m) 0
  refine riemann isOpen_interior d.connected (k.isBounded.subset interior_subset)
    (h.marked (Nat.zero_le m) 0) ?_
  obtain ⟨χ,a⟩ := d
  exact disk_hull a

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
