module

public import MandelbrotArea.SewTrimBasic

/-!
# A significant gap contains a nonempty word at every finer level
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {K M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {ω : List C(I,ℂ)}

public theorem PhysicalWord.no_empty (v : PhysicalWord f p cL α a β b ω)
    (g : DiskGap K D L α β a b) (i : K ⊆ M) (k : M.Finite)
    (h : g.essential cL f (i.trans p)) : ω ≠ [] := by
  intro empty
  subst ω
  obtain ⟨eq, u⟩ := PhysicalWord.nil_iff.mp v
  subst b
  have fine : DiskGap M D L α β a a := by
    refine ⟨u.left, u.right, g.lt, ?_⟩
    intro t ht z m r
    have j := Ioo_subset_Icc_self ht
    have hit : DiskHit M D L t z := ⟨u.left.ordered u.right j, m, r⟩
    exact g.forgotten ht hit ((u.mark k j hit).symm ▸ g.left.mark)
  have paths : g.path cL f (i.trans p) = fine.path cL f p :=
    (g.join cL f (i.trans p)).same_path (fine.join cL f p)
  apply h
  rw [paths]
  intro W w
  obtain ⟨η, s, t⟩ := u.peripheral le_rfl le_rfl fine W w
  exact ⟨η, s.shrink i, t⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
