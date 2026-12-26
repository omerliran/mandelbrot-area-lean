module

public import MandelbrotArea.CommonReturnBasic
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Connected filled sets for locally defined limit returns
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {E V K : Set ℂ} {f : ℂ → ℂ}

private lemma square_preconnected (k : IsCompact K) (c : IsPreconnected K) (z : 0 ∈ K) :
    IsPreconnected (squarePre K) := by
  have o := Complex.isOpenQuotientMap_pow 2
  have cp : IsCompact (univ ∩ (fun z : ℂ ↦ z^2) ⁻¹' K) := by
    rw [univ_inter]
    exact square_compact k
  have h := preconnected_preimage o.continuous o.isOpenMap isOpen_univ cp c z
    (fun _ _ _ _ e d ↦ (eq_zero_of_pow_eq_zero e).trans (eq_zero_of_pow_eq_zero d).symm)
  rwa [univ_inter] at h

/-- A compact connected target through the critical value has a connected
preimage in the source. Only the two open chart domains are used. -/
public lemma pull_preconnected (h : QuadraticLike f E V) (k : IsCompact K) (sub : K ⊆ V)
    (c : IsPreconnected K) (z : f 0 ∈ K) : IsPreconnected (E ∩ f ⁻¹' K) := by
  obtain ⟨ψ,φ,a,b,p,e⟩ := h.degree_two
  let T := invFunOn φ disk '' K
  have u : T ⊆ disk := by
    rintro _ ⟨y,hy,rfl⟩
    exact (invFunOn_pos (b.bij.surjOn (sub hy))).1
  have v : squarePre T ⊆ disk := fun _ m ↦ disk_unsquare (u m)
  have center : 0 ∈ T := by
    have r : f 0 = φ 0 := by simpa [p] using e 0 Charts.center_mem
    exact ⟨f 0,z,by rw [r,b.bij.invOn_invFunOn.1 Charts.center_mem]⟩
  have t := b.inverse.continuousOn.mono sub
  have conn : IsPreconnected (squarePre T) :=
    square_preconnected (k.image_of_continuousOn t) (c.image _ t) center
  have eq : E ∩ f ⁻¹' K = ψ '' squarePre T := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx,fx⟩
      obtain ⟨w,hw,rfl⟩ := a.bij.surjOn hx
      refine ⟨w,⟨f (ψ w),fx,?_⟩,rfl⟩
      rw [e w hw]
      exact b.bij.invOn_invFunOn.1 (disk_square hw)
    rintro _ ⟨w,hw,rfl⟩
    have m := v hw
    obtain ⟨y,hy,d⟩ := hw
    change invFunOn φ disk y = w^2 at d
    refine ⟨a.bij.mapsTo m,?_⟩
    change f (ψ w) ∈ K
    rwa [e w m,← d,b.bij.invOn_invFunOn.2 (sub hy)]
  rw [eq]
  exact conn.image ψ (a.analytic.continuousOn.mono v)

/-- Pull back the closed source repeatedly, then pass to the nested
intersection. No extension of the return outside the source is needed. -/
public theorem Model.connected (h : Model f E V) : IsConnected (filled f E) := by
  let P := fun K : Set ℂ ↦ E ∩ f ⁻¹' K
  let W := fun n : ℕ ↦ P^[n] (closure E)
  have step (n : ℕ) : W (n+1) = E ∩ f ⁻¹' W n := iterate_succ_apply' P n _
  have nested (n : ℕ) : W (n+1) ⊆ W n := by
    induction n with
    | zero => exact inter_subset_left.trans subset_closure
    | succ n ih =>
      rw [step (n+1)]
      exact (inter_subset_inter_right E (preimage_mono ih)).trans (step n).ge
  have facts (n : ℕ) : W n ⊆ closure E ∧ filled f E ⊆ W n ∧
      IsCompact (W n) ∧ IsPreconnected (W n) := by
    induction n with
    | zero =>
      obtain ⟨ψ,_,a,_⟩ := h.quad.degree_two
      have pre : IsPreconnected E := by
        rw [← a.bij.image_eq]
        exact (convex_ball _ _).isPreconnected.image ψ a.analytic.continuousOn
      exact ⟨Subset.rfl,h.inside.trans subset_closure,h.quad.relatively_compact,pre.closure⟩
    | succ n ih =>
      obtain ⟨sub,inside,k,c⟩ := ih
      have v := sub.trans h.quad.inside
      rw [step]
      exact ⟨inter_subset_left.trans subset_closure,fun _ m ↦ ⟨h.inside m,inside (h.forward m)⟩,
        h.quad.proper _ v k,pull_preconnected h.quad k v c (inside h.value)⟩
  have limit : filled f E = ⋂ n, W n := by
    refine Subset.antisymm (subset_iInter fun n ↦ (facts n).2.1) ?_
    intro z hz n
    have hn := mem_iInter.mp hz (n+1)
    clear hz
    induction n generalizing z with
    | zero => exact (show z ∈ E ∩ f ⁻¹' W 0 from hn).1
    | succ n ih =>
      rw [iterate_succ_apply]
      rw [step] at hn
      exact ih hn.2
  refine ⟨⟨0,h.critical⟩,?_⟩
  rw [limit]
  exact nested_preconnected nested (fun n ↦ (facts n).2.2.1) (fun n ↦ (facts n).2.2.2)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
