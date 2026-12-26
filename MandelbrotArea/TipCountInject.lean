module

public import MandelbrotArea.TipCountBasic

/-!
# Injective projection of terminal values from a noncritical start

The second lift is nonzero at time zero by hypothesis and at every
positive time by forward invariance of the marks. Thus its sign can
be compared with the first lift on the whole closed interval.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m : ℕ} {x a : ℂ} {P : ℂ ≃ₜ ℂ} {γ : C(I,ℂ)}

public theorem tipValues_injective (c : Cycles m x P) (mγ : ∀ t, t ≠ 0 → γ t ∉ labels m x)
    (j : ℕ) (v : a ≠ 0) : InjOn (P ∘ quad x) (tipValues x P (j+1) a γ) := by
  rintro _ ⟨ξ,l,rfl,f⟩ _ ⟨η,r,rfl,g⟩ b
  rw [iterate_succ_apply] at f g
  have off (t : I) (ht : t ≠ 0) :
      projectPath x P η t ∉ (P ∘ quad x)^[j] ⁻¹' labels m x := by
    rw [mem_preimage,← project_iterate,g]
    exact mγ t ht
  have eq := push_tip c (f.trans g.symm) off b
  have ne (t : I) (_ : t ∈ univ) : η t ≠ 0 := by
    rcases eq_or_ne t 0 with rfl | ht
    · exact r ▸ v
    intro z
    apply off t ht
    change (P ∘ quad x)^[j+1] (η t) ∈ labels m x
    rw [z]
    exact c.maps.iterate (j+1) ⟨0,Nat.zero_le _,rfl⟩
  rcases pushed_sign (x := x) (P := P) isPreconnected_univ ξ.continuous.continuousOn
    η.continuous.continuousOn (fun t _ => DFunLike.congr_fun eq t) ne with h | h
  · exact h (mem_univ 1)
  have z : ξ 0 = -η 0 := h (mem_univ 0)
  rw [l,r] at z
  exact (v (neg_eq_self.mp z.symm)).elim

end MandelbrotArea.Periods.Renorm.Coverage.Surface
