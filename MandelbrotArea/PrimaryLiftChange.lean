module

public import MandelbrotArea.PrimaryLiftMarked
import MandelbrotArea.PrimaryLiftContract
import MandelbrotArea.PrimaryLiftLabel
import MandelbrotArea.PrimaryLiftSame

/-!
# Independence of the push in the initial central disk
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {c : ℂ} {s : ℝ} {ψ φ : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {P Q : ℂ ≃ₜ ℂ} {η : C(I,ℂ)}

/-- Changing the push of the last critical value preserves the marked
class of the projection. The quotient fixes the unique central label. -/
public lemma Tower.change_push (h : Tower b m c ψ φ s G)
    (a : Push m c (interior (piece m c ψ φ s G 0 0)) P)
    (d : Push m c (interior (piece m c ψ φ s G 0 0)) Q)
    (g : Horizontal (labels m c) (projectPath c P η)) :
    Same (labels m c) (projectPath c P η) (projectPath c Q η) := by
  let R := P.symm.trans Q
  have e (z : ℂ) : R (P z) = Q z := by simp [R]
  have zero : R 0 = 0 := by
    simpa only [a.value,d.value] using e ((quad c)^[m+1] 0)
  obtain ⟨A,k,i,p⟩ := a.support
  obtain ⟨B,l,j,q⟩ := d.support
  have fix (z : ℂ) (v : z ∉ A ∪ B) : R z = z := by
    simpa only [p z (fun w => v (Or.inl w)),q z (fun w => v (Or.inr w))] using e z
  obtain ⟨χ,b₀,o⟩ := h.center_chart
  obtain ⟨F,t,u,v,w⟩ := contract_supported b₀ o zero (k.union l) (union_subset i j) fix
  have rigid (r : I) (z : ℂ) (y : z ∈ labels m c ∨ F (r,z) ∈ labels m c) :
      F (r,z) = z := by
    by_cases b' : z ∈ interior (piece m c ψ φ s G 0 0)
    · have hz : z = 0 := by
        rcases y with y|y
        · exact h.avoids y (interior_subset b')
        exact (w r).2.2.1 z b' (h.avoids y (interior_subset ((w r).1 z b')))
      rw [hz,(w r).2.1]
    exact (w r).2.2.2 z b'
  let γ := projectPath c P η
  refine same_square (fun z => F (z.1,γ z.2))
    (t.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd)))
    (fun r => u (γ r)) (fun r => (v (γ r)).trans (e _))
    (fun r => rigid r _ (Or.inl g.1)) (fun r => rigid r _ (Or.inl g.2.1)) ?_
  intro z s₀ s₁ y
  rw [rigid z.1 (γ z.2) (Or.inr y)] at y
  exact g.2.2.2.2 z.2 s₀ s₁ y

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
