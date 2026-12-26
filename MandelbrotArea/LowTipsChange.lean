module

public import MandelbrotArea.LowTipsBasic

/-!
# Transporting a capped witness between covers and representatives
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U V : Set ℂ} {x y : ℂ} {f : ℂ → ℂ}
  {τ ξ : C(I,ℂ)} {Idx : Type} {S : Layout Idx} {X Y : Side S} {r s : ℝ}
  {G H : ℂ → ℂ}

public theorem CapWitness.change {J : Type} {T : Layout J} {A B : Side T} {P Q : Set ℂ}
    (h : CapWitness M U V x y G X Y r τ) (a : U ⊆ P) (b : V ⊆ Q)
    (c : ContinuousOn f disk) (k : MapsTo f disk disk)
    (l : MapsTo f (X.lowBand r) (A.lowBand s))
    (m : MapsTo f (Y.lowBand r) (B.lowBand s)) (e : EqOn (H ∘ f) G disk) :
    CapWitness M P Q x y H A B s τ := by
  obtain ⟨γ,η,ρ,v,j,d,p,q⟩ := h
  let w : C(I,ℂ) := ⟨f ∘ v,c.comp_continuous v.continuous d.inside⟩
  have j' : CapJoin M P Q x y γ η ρ :=
    ⟨⟨j.first.start,fun t => a (j.first.inside t),j.first.miss⟩,
      ⟨j.last.start,fun t => b (j.last.inside t),j.last.miss⟩,j.start,j.finish,j.miss⟩
  exact ⟨γ,η,ρ,w,j',⟨l d.left,m d.right,fun t => k (d.inside t)⟩,
    fun t => (p t).trans (e (d.inside t)).symm,q⟩

public theorem CapWitness.same (h : CapWitness M U V x y G X Y r τ) (d : Same M τ ξ) :
    CapWitness M U V x y G X Y r ξ := by
  obtain ⟨γ,η,ρ,v,j,l,p,q⟩ := h
  exact ⟨γ,η,ρ,v,j,l,p,d.symm.trans q⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
