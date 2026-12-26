module

public import MandelbrotArea.DiskDepthBasic

/-!
# Pulling an earlier cut through a linked disk layer
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m h j k : ℕ} {ψ φ : ℂ → ℂ} {s : ℝ}
  {G : ℕ → ℂ → ℂ} {D E : ℂ → Set ℂ} {T : ℂ → ℂ}

/-- Both maps pull back the disk cut through the same parent labels. -/
public theorem PullCut.step (c : Cycles m x P) (p : j ≤ h)
    (e : T = quad x ∨ T = P ∘ quad x)
    (u : PullCut m x P ψ φ s G k h D T j)
    (l : DiskLink x P (markSet m x P h) D E) :
    PullCut m x P ψ φ s G k (h+1) E T (j+1) := by
  intro i hi z
  have link (b : ℂ) (q : (P ∘ quad x)^[j] b = (quad x)^[i] 0) :
      T z ∈ D b ↔ ∃ a, (P ∘ quad x) a = b ∧ z ∈ E a := by
    have hb : b ∈ markSet m x P h := markSet_mono c p ⟨i,hi,q.symm⟩
    rcases e with rfl | rfl
    · exact l.raw b hb z
    · exact l.pushed b hb z
  simp only [iterate_succ_apply,Nat.add_sub_add_right]
  rw [u i hi]
  constructor
  · rintro ⟨b,q,t⟩
    obtain ⟨a,rfl,v⟩ := (link b q).mp t
    exact ⟨a,q,v⟩
  rintro ⟨a,q,t⟩
  exact ⟨_,q,(link _ q).mpr ⟨a,rfl,t⟩⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
