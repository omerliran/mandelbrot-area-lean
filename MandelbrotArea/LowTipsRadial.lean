module

public import MandelbrotArea.LowTipsBasic

/-!
# Capped representatives from a lifted middle with low tips
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U V : Set ℂ} {x y : ℂ} {Idx : Type} {S : Layout Idx} {X Y : Side S}
  {r : ℝ} {G : ℂ → ℂ} {v τ : C(I,ℂ)}

public theorem CapProjection.has_witness (h : CapProjection M U V x y G X Y r)
    (p : LowTips X Y r v) : ∃ τ, CapWitness M U V x y G X Y r τ := by
  obtain ⟨f,d⟩ := h.left
  obtain ⟨g,e⟩ := h.right
  let η : C(I,ℂ) := ⟨G ∘ v,h.cont.comp_continuous v.continuous p.inside⟩
  have c : CapMiddle M U V η :=
    ⟨h.first p.left,h.last p.right,fun t => h.miss _ (p.inside t)⟩
  have k := c.radial d e
  exact ⟨k.path,_,η,_,v,k,p,fun _ => rfl,JoinedIn.refl ⟨rfl,rfl,k.avoids⟩⟩

public theorem CapWitness.ends (h : CapWitness M U V x y G X Y r τ) : τ 0 = x ∧ τ 1 = y := by
  obtain ⟨_,_,_,_,k,_,_,s⟩ := h
  exact ⟨s.zero.symm.trans k.zero,s.one.symm.trans k.one⟩

public theorem CapWitness.horizontal (h : CapWitness M U V x y G X Y r τ)
    (a : x ∈ M) (b : y ∈ M) : Horizontal M τ := by
  obtain ⟨_,_,_,_,k,_,_,s⟩ := h
  exact s.symm.horizontal (k.horizontal a b)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
