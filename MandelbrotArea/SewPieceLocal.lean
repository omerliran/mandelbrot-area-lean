module

public import MandelbrotArea.SewPieceBasic

/-!
# Capped segments contained in a single disk collar
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {K M N U : Set ℂ} {D : ℂ → Set ℂ} {C : ℂ → ℂ}
  {L : ℝ → ℂ} {α β : ℝ} {χ : ℂ → ℂ → ℂ}

public theorem DiskCollar.no_kept (d : DiskCollar M D a U C)
    (m : DiskLayer M D) (e : K ⊆ M) (h : a ∉ K) : Disjoint U K := by
  refine disjoint_left.mpr ?_
  intro z u v
  have ne : z ≠ a := fun eq => h (eq ▸ v)
  exact disjoint_left.mp (d.disjoint z (e v) ne) u
    (interior_subset (m.pointed z (e v)).interior)

public theorem CutPiece.inside (r : CutPiece K M D L α β a b)
    (d : DiskCollar M D a U C) (w : ∀ s ∈ Icc α β, L s ∈ U)
    (cL : ContinuousOn L (Icc 0 1)) (f : DiskFrames N D χ) (p : M ⊆ N) (e : K ⊆ M) :
    b = a ∧ ∀ t, r.path cL f p e t ∈ U := by
  have eq : b = a := by
    by_contra ne
    exact disjoint_left.mp (d.disjoint b r.right.mark ne) (w β (right_mem_Icc.mpr r.le))
      r.right.point
  subst b
  have cap := (r.caps cL f p e).change (Subset.refl K) d.contains d.contains
  exact ⟨rfl, cap.inside (fun t => w _ (leafTime_closed r.le t))⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
