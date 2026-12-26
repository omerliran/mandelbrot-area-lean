module

public import MandelbrotArea.SeedStripBasic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A mark exposed to a complementary component

A closed contact set that spreads locally along a diagram contains
the entire arc through any unmarked contact and hence an endpoint mark.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

/-- Propagate contact along an arc to a mark. The set of contacts
may be any closed set that locally contains the diagram at its
unmarked contacts. -/
public theorem contact_mark {X : Type*} [TopologicalSpace X] {K M T : Set X}
    (closed : IsClosed T) (hit : (K ∩ T).Nonempty)
    (arcs : ∀ z ∈ K, z ∉ M → ∃ E ⊆ K \ M, IsPreconnected E ∧ z ∈ E ∧ (closure E ∩ M).Nonempty)
    (spread : ∀ z ∈ K, z ∉ M → z ∈ T → ∃ V ∈ 𝓝 z, V ∩ K ⊆ T) :
    ∃ z ∈ M, z ∈ T := by
  obtain ⟨z,k,t⟩ := hit
  by_cases m : z ∈ M
  · exact ⟨z,m,t⟩
  obtain ⟨E,sub,c,e,y,f,b⟩ := arcs z k m
  suffices all : E ⊆ T from ⟨y,b,closure_minimal all closed f⟩
  intro w u
  by_contra a
  have cover : E ⊆ T ∪ closure (E \ T) :=
    fun _ q ↦ or_iff_not_imp_left.mpr fun r ↦ subset_closure ⟨q,r⟩
  obtain ⟨x,i,j,l⟩ := isPreconnected_closed_iff.mp c _ _ closed isClosed_closure
    cover ⟨z,e,t⟩ ⟨w,u,subset_closure ⟨u,a⟩⟩
  obtain ⟨V,v,p⟩ := spread x (sub i).1 (sub i).2 j
  obtain ⟨r,h,g,d⟩ := mem_closure_iff_nhds.mp l V v
  exact d (p ⟨h,(sub g).1⟩)

variable {M K : Set ℂ}

/-- A component meeting one of the two local sides contains that
side, so its closure contains the nearby part of the diagram. -/
public theorem exposed_mark (k : IsCompact K) (n : K.Nonempty) (o : (0:ℂ) ∉ K)
    (arcs : ∀ z ∈ K, z ∉ M → ∃ E ⊆ K \ M, IsPreconnected E ∧ z ∈ E ∧ (closure E ∩ M).Nonempty)
    (sides : ∀ z ∈ K, z ∉ M → ∃ V ∈ 𝓝 z, ∃ A B : Set ℂ, A ⊆ Kᶜ ∧ B ⊆ Kᶜ ∧
      IsPreconnected A ∧ IsPreconnected B ∧ V \ K ⊆ A ∪ B ∧
      V ∩ K ⊆ closure A ∩ closure B) :
    ∃ z ∈ M, z ∈ closure (connectedComponentIn Kᶜ (0:ℂ)) := by
  let U := connectedComponentIn Kᶜ (0:ℂ)
  have base : 0 ∈ U := mem_connectedComponentIn o
  have off : U ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hit : (K ∩ closure U).Nonempty := by
    by_contra miss
    have sub : closure U ⊆ Kᶜ := fun z h l ↦ miss ⟨z,l,h⟩
    have c : IsClosed U := isClosed_of_closure_subset
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure base) sub)
    have whole : U = univ :=
      (show IsClopen U from ⟨c,k.isClosed.isOpen_compl.connectedComponentIn⟩).eq_univ ⟨0,base⟩
    obtain ⟨z,q⟩ := n
    exact off (show z ∈ U by rw [whole]; exact mem_univ z) q
  refine contact_mark isClosed_closure hit arcs ?_
  intro z i a t
  obtain ⟨V,v,A,B,sa,sb,ca,cb,cover,both⟩ := sides z i a
  obtain ⟨x,l,u⟩ := mem_closure_iff_nhds.mp t V v
  refine ⟨V,v,?_⟩
  rw [connectedComponentIn_eq u]
  rcases cover (show x ∈ V \ K from ⟨l,off u⟩) with h|h
  · exact (both.trans inter_subset_left).trans (closure_mono (ca.subset_connectedComponentIn h sa))
  exact (both.trans inter_subset_right).trans (closure_mono (cb.subset_connectedComponentIn h sb))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
