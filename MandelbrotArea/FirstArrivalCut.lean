module

public import MandelbrotArea.FirstArrivalBasic

/-!
# Cutting a physical word at the first contact with a new disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {D : ℂ → Set ℂ} {M N : Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {ω : List C(I,ℂ)} {γ : C(I,ℂ)}

public theorem PhysicalWord.arrival_cut {l q : List C(I,ℂ)}
    (v : PhysicalWord f p cL α a β b ω)
    (k : M.Finite) (e : ω = (l ++ [γ]) ++ q)
    (n : γ 1 ∉ sourcesOf (l ++ [γ])) :
    ∃ r ∈ Ioc α β, Arrival f p cL α a r (γ 1) (l ++ [γ]) := by
  induction v generalizing l with
  | nil => simp at e
  | @cons α β s t a b z ω u g ess rest ih =>
    have earlier (τ : ℝ) (lo : α ≤ τ) (y : ℂ) (hit : DiskHit M D L τ y) :
        y = a ∨ t ≤ τ := by
      rcases le_or_gt τ s with h | h
      · exact .inl (u.mark k ⟨lo,h⟩ hit)
      exact .inr (le_of_not_gt fun j => g.clear τ ⟨h,j⟩ y hit.mark hit.point)
    have head (v : List C(I,ℂ)) :
        sourcesOf (g.path cL f p :: v) = insert a (sourcesOf v) := by
      simp only [sourcesOf, List.map_cons, List.toFinset_cons, DiskGap.path_zero]
    have lt := u.le.trans_lt g.lt
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons_append] at e
      obtain ⟨rfl,_⟩ := List.cons.inj e
      rw [List.nil_append, g.path_one] at n ⊢
      refine ⟨t,⟨lt,rest.ends.2.2⟩, .cons u g ess (.nil g.right.connector),lt,n,?_⟩
      intro τ h y hit
      rw [head, Finset.mem_insert]
      exact .inl ((earlier τ h.1 y hit).resolve_right h.2.not_ge)
    | cons ξ l =>
      simp only [List.cons_append] at e
      obtain ⟨rfl,tail⟩ := List.cons.inj e
      rw [List.cons_append] at n ⊢
      have fresh := n
      rw [head, Finset.mem_insert] at fresh
      obtain ⟨r,h,arr⟩ := ih tail (fun m => fresh (.inr m))
      have ar := lt.trans h.1
      refine ⟨r,⟨ar,h.2⟩,.cons u g ess arr.word,ar,n,?_⟩
      intro τ j y hit
      rw [head, Finset.mem_insert]
      exact (earlier τ j.1 y hit).imp_right fun w => arr.before τ ⟨w,j.2⟩ y hit

end MandelbrotArea.Periods.Renorm.Coverage.Surface
