module

public import MandelbrotArea.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Connectedness of the filled set of a proper map

If the preimage of a compact connected set is compact and one fiber is
a singleton, openness makes that preimage connected. Apply this at each
depth, then take a decreasing intersection. All sets here live in the
plane. Neither a straightening theorem nor an assumption of connectedness
of a little Julia set is needed.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

private lemma project {f : ℂ → ℂ} {U K A B : Set ℂ}
    (cf : Continuous f) (of' : IsOpenMap f) (op : IsOpen U)
    (cp : IsCompact (U ∩ f ⁻¹' K)) (hc : IsPreconnected K)
    (ha : IsOpen A) (hb : IsOpen B) (cov : U ∩ f ⁻¹' K ⊆ A ∪ B)
    (no : (U ∩ f ⁻¹' K) ∩ (A ∩ B) = ∅) (yes : ((U ∩ f ⁻¹' K) ∩ A).Nonempty) :
    K ⊆ f '' (U ∩ A) := by
  let V := f '' (U ∩ A)
  let C := f '' ((U ∩ f ⁻¹' K) \ B)
  have cl : IsClosed C := ((cp.diff hb).image cf).isClosed
  have cv : K ∩ V ⊆ C := by
    rintro y ⟨hy,x,⟨hx,a⟩,rfl⟩
    refine ⟨x,⟨⟨hx,hy⟩,fun b ↦ ?_⟩,rfl⟩
    exact notMem_empty x (no ▸ (show x ∈ (U ∩ f ⁻¹' K) ∩ (A ∩ B) from ⟨⟨hx,hy⟩,a,b⟩))
  have vc : C ⊆ V := by
    rintro y ⟨x,⟨m,b⟩,rfl⟩
    exact ⟨x,⟨m.1,(cov m).resolve_right b⟩,rfl⟩
  have hit : (K ∩ V).Nonempty := by
    obtain ⟨x,hx,a⟩ := yes
    exact ⟨f x,hx.2,x,⟨hx.1,a⟩,rfl⟩
  have h := hc V Cᶜ (of' _ (op.inter ha)) cl.isOpen_compl
    (fun y _ ↦ or_iff_not_imp_left.mpr fun o h ↦ o (vc h)) hit
  intro y hy
  by_contra hn
  obtain ⟨z,hz,o,k⟩ := h ⟨y,hy,fun c ↦ hn (vc c)⟩
  exact k (cv ⟨hz,o⟩)

public theorem preconnected_preimage {f : ℂ → ℂ} {U K : Set ℂ}
    (cf : Continuous f) (of' : IsOpenMap f) (op : IsOpen U)
    (cp : IsCompact (U ∩ f ⁻¹' K)) (hc : IsPreconnected K)
    {b : ℂ} (hb : b ∈ K) (unique : ∀ x ∈ U, ∀ y ∈ U, f x = b → f y = b → x = y) :
    IsPreconnected (U ∩ f ⁻¹' K) := by
  intro A B a b' cov ha hB
  by_contra hn
  have no := not_nonempty_iff_eq_empty.mp hn
  obtain ⟨x,⟨hx,xA⟩,ex⟩ := project cf of' op cp hc a b' cov no ha hb
  obtain ⟨y,⟨hy,yB⟩,ey⟩ := project cf of' op cp hc b' a (by rwa [union_comm])
    (by rwa [inter_comm B]) hB hb
  obtain rfl := unique x hx y hy ex ey
  exact hn ⟨x,⟨hx,show f x ∈ K by rwa [ex]⟩,xA,yB⟩

public theorem nested_preconnected {K : ℕ → Set ℂ}
    (step : ∀ i, K (i+1) ⊆ K i) (cp : ∀ i, IsCompact (K i))
    (con : ∀ i, IsPreconnected (K i)) : IsPreconnected (⋂ i, K i) := by
  let S := ⋂ i, K i
  have cl : IsClosed S := isClosed_iInter fun i ↦ (cp i).isClosed
  have finite {O : Set ℂ} (op : IsOpen O) (covers : S ⊆ O) : ∃ i, K i ⊆ O := by
    by_contra! h
    have ne (i : ℕ) : (K i \ O).Nonempty := not_subset.mp (h i) |>.elim
      fun x hx ↦ ⟨x,hx⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun i ↦ K i \ O) (fun i ↦ sdiff_subset_sdiff (step i) (Subset.rfl)) ne
      ((cp 0).diff op) (fun i ↦ ((cp i).diff op).isClosed)
    exact (mem_iInter.mp hx 0).2 (covers (mem_iInter.mpr fun i ↦ (mem_iInter.mp hx i).1))
  intro A B a b cov ha hb
  by_contra no
  have d : Disjoint (S \ B) (S \ A) := disjoint_left.mpr fun _ x y ↦ (cov x.1).elim y.2 x.2
  obtain ⟨U,V,u,v,subU,subV,dis⟩ := normal_separation (cl.sdiff b) (cl.sdiff a) d
  obtain ⟨n,all⟩ := finite (u.union v) (fun x hx ↦ by
    by_cases e : x ∈ A
    · exact Or.inl (subU ⟨hx,fun h ↦ no ⟨x,hx,e,h⟩⟩)
    · exact Or.inr (subV ⟨hx,e⟩))
  obtain ⟨x,hx,e⟩ := ha
  obtain ⟨y,hy,f⟩ := hb
  obtain ⟨z,_,zu,zv⟩ := con n U V u v all
    ⟨x,mem_iInter.mp hx n,subU ⟨hx,fun h ↦ no ⟨x,hx,e,h⟩⟩⟩
    ⟨y,mem_iInter.mp hy n,subV ⟨hy,fun h ↦ no ⟨y,hy,h,f⟩⟩⟩
  exact disjoint_left.mp dis zu zv

end
end MandelbrotArea.Periods.Renorm
