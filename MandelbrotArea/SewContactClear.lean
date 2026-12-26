module

public import MandelbrotArea.SewContactBasic

/-!
# A connector at a forgotten mark misses every retained disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a : ℂ} {K M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)}

public theorem Connector.clear (u : Connector f p cL α β a)
    (k : M.Finite) (i : K ⊆ M) (na : a ∉ K) :
    ∀ t ∈ Icc α β, ∀ z ∈ K, L t ∉ D z := by
  intro t r z w v
  have h : DiskHit M D L t z := ⟨u.left.ordered u.right r,i w,v⟩
  exact na (u.mark k r h ▸ w)

public theorem Connector.cut (u : Connector f p cL α β a)
    (k : M.Finite) (i : K ⊆ M) (na : a ∉ K) :
    CutPiece K M D L α β a a := by
  refine ⟨u.left,u.right,u.le,?_⟩
  intro t r v
  exact u.clear k i na t r _ v (interior_subset (f.layer.pointed _ (p (i v))).interior)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
