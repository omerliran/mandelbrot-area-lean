module

public import MandelbrotArea.SheetCountBasic

/-!
# Moving an accessible tip within its lifted end

Join the old and new tips in the same low band and append the image
of that path under the physical sheet to the original cap.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {i : Idx} {X : Side S} {r : ℝ}
  {a w : ℂ} {G Q : ℂ → ℂ}

public theorem FromMark.reach (h : FromMark Q G X r a) (l : X.atLabel i)
    (q : r ≤ 1) (k : w ∈ X.lowBand r) :
    ∃ γ, OpenCap (Q ⁻¹' S.marks) (Q ⁻¹' S.pool i r) a γ ∧ γ 1 = G w := by
  obtain ⟨j,z,γ,b,m,c,e⟩ := h.cap
  rw [b.unique l] at c
  obtain ⟨v,u,t,p⟩ := X.low_path q m k
  let η : C(I,ℂ) := ⟨G ∘ v,h.sheet.cont.comp_continuous v.continuous (fun s => (p s).1)⟩
  have start : γ 1 = η 0 := e.trans (congrArg G u.symm)
  have inside (s : I) : η s ∈ Q ⁻¹' S.pool i r := by
    change Q (G (v s)) ∈ S.pool i r
    rw [h.sheet.over _ (p s).1]
    exact Side.in_pool l (p s)
  exact ⟨_,c.follow start inside (fun s => h.sheet.avoids (p s).1) 1,
    (followTip_one start 1).trans (congrArg G t)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
