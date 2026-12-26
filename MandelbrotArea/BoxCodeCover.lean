module

public import MandelbrotArea.BoxCodeBasic

/-!
# Covering a coded physical leaf by its box's fixed endpoint pair
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m h : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {d : DiskFrames (markSet m x P h) D χ} {S : Layout (Fin (m+1))}
  {Z₁ : ℂ → Finset (List C(I,ℂ))} {R₁ : Finset (ℂ × ℂ)}

public theorem fullCode.cover (f : fullCode d Z₁ L)
    (c : Cycles m x P) (g : L ∈ S.physicalLeaves)
    (v : ∀ l : Lane S, ∃ y ∈ R₁, FixedPair D m x P l.rep y) :
    coveredByCodes d S.physicalLeaves R₁ Z₁ L := by
  refine ⟨g,?_⟩
  obtain ⟨l,r,s,rfl⟩ := g
  obtain ⟨y,e,w⟩ := v l
  obtain ⟨left,right⟩ := w.2.2 r (Ioo_subset_Icc_self s)
  obtain ⟨a,b,u,t,code⟩ := f
  have p := markSet_mono c (Nat.zero_le h)
  have ha := (left.enlarge p).unique d.layer (u.enlarge p)
  have hb := (right.enlarge p).unique d.layer (t.enlarge p)
  refine ⟨y,e,?_⟩
  rwa [ha,hb]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
