module

public import MandelbrotArea.BoundaryTrailBasic
public import MandelbrotArea.BoundaryTrailCuts
import MandelbrotArea.ReturnFrameShrink
import MandelbrotArea.CommonReturnPull

/-!
# Inner disks of a weak frame and their successive critical pullbacks
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i : ℕ} {E V Y : Set ℂ} {x : ℂ} {r : ℝ} {ψ φ : ℂ → ℂ} {b : Sizes}

/-- The weak collar keeps the closure of the source compact inside the target. -/
public lemma Weak.normal_degree (h : Weak b m n x ψ φ) :
    QuadraticLike (normalized m x) (ψ '' disk) (φ '' disk) := by
  have c := (isCompact_closedBall _ _).image_of_continuousOn
    (h.base.target.analytic.continuousOn.mono b.small_disk)
  have s := closure_minimal h.collar c.isClosed
  have l := h.base.lift
  exact ⟨l.open_source,l.open_target,c.of_isClosed_subset isClosed_closure s,
    s.trans (image_mono b.small_disk),(normalized_analytic m x).mono (subset_univ _),
    l.maps,l.proper,l.degree_two⟩

public lemma Weak.inner (h : Weak b m n x ψ φ) :
    Inner m x (ψ '' disk) (φ '' disk) (ψ '' disk) :=
  ⟨h.normal_degree,⟨ψ,h.base.source⟩,Subset.rfl,inter_subset_left⟩

/-- Every point returning to the source lies in each larger chart radius. -/
public lemma Weak.smaller_adjacent (h : Weak b m n x ψ φ) (p : b.r < r) :
    (ψ '' disk) ∩ (normalized m x) ⁻¹' (ψ '' disk) ⊆ ψ '' ball 0 r :=
  fun _ w => image_mono (closedBall_subset_ball p) (h.early_point w.1 w.2)

public lemma Weak.smaller (h : Weak b m n x ψ φ) (p : b.r < r) (q : r < 1) :
    Inner m x (ψ '' disk) (φ '' disk) (ψ '' ball 0 r) := by
  have s : ψ '' ball 0 r ⊆ ψ '' disk := image_mono (ball_subset_ball q.le)
  refine ⟨h.normal_degree,?_,s,fun _ w => h.smaller_adjacent p ⟨w.1,s w.2⟩⟩
  rw [← shrink_disk ψ (b.inner.trans p)]
  exact ⟨_,shrink_chart h.base.source (b.inner.trans p) q⟩

/-- Each cut is a disk while every target used in its construction
contains the first marked value. -/
public lemma Inner.cut_round (h : Inner m x E V Y) (v : dyn x m ≠ 0)
    (p : ∀ j, 1 ≤ j → j ≤ i → (mark m j).eval x ∈ Y) :
    Round (cut m x Y i) := by
  induction i with
  | zero => rw [cut_zero]; exact h.disk
  | succ i ih =>
    obtain ⟨φ,t⟩ := ih (fun j a s => p j a (Nat.le_succ_of_le s))
    have a : cut m x Y i ⊆ closure E := cut_sub.trans (h.sub.trans subset_closure)
    have l : (mark m 1).eval x ∈ cut m x Y i :=
      (cut_mark v).mpr (fun j s => p _ (by omega) (by omega))
    have f : normalized m x 0 ∈ cut m x Y i := by
      simpa [mark_next v,mark_zero] using l
    obtain ⟨ψ,d,_⟩ := pull_disk h.degree t (a.trans h.degree.inside)
      (h.degree.relatively_compact.isBounded.subset a) f
    rw [h.next]
    exact ⟨ψ,d⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
