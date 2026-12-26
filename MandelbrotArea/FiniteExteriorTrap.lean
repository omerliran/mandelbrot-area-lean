module

public import MandelbrotArea.FiniteExteriorBasic

/-!
# Agreement outside a finite inverse image

A push supported in a set whose first n forward images lie in D leaves
the n-step inverse image of D unchanged. The n-step maps agree on its
complement.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows

/-- A first step landing in K forces both endpoints into D. Outside K
the first steps coincide, so it suffices to compare the remaining steps. -/
public theorem pushed_agrees {α : Type*} {f P : α → α} {D K : Set α} {n : ℕ}
    (fix : ∀ x ∉ K, P x = x) (keep : MapsTo P K K)
    (trap : ∀ r < n, MapsTo (f^[r]) K D) :
    ((P ∘ f)^[n]) ⁻¹' D = (f^[n]) ⁻¹' D ∧
      EqOn ((P ∘ f)^[n]) (f^[n]) ((f^[n]) ⁻¹' D)ᶜ := by
  induction n with
  | zero => exact ⟨rfl,fun _ _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨pre,off⟩ := ih (fun r h ↦ trap r (Nat.lt_succ_of_lt h))
    have last := trap n (Nat.lt_succ_self n)
    constructor
    · ext x
      rw [mem_preimage,mem_preimage,iterate_succ_apply,iterate_succ_apply,comp_apply,
        ← mem_preimage,pre,mem_preimage]
      by_cases h : f x ∈ K
      · exact iff_of_true (last (keep h)) (last h)
      rw [fix _ h]
    intro x hx
    rw [mem_compl_iff,mem_preimage,iterate_succ_apply] at hx
    have h : f x ∉ K := fun v ↦ hx (last v)
    rw [iterate_succ_apply,iterate_succ_apply,comp_apply,fix _ h]
    exact off hx

end MandelbrotArea.Periods.Renorm.Coverage.Windows
