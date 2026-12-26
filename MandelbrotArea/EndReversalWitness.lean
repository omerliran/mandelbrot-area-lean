module

public import MandelbrotArea.EndReversalPieces

/-!
# Reversal exchanges the two lifted ends of a capped path
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U V : Set ℂ} {x y : ℂ} {γ η ρ τ : C(I,ℂ)}
  {Idx : Type} {S : Layout Idx} {X Y : Side S} {r : ℝ} {G : ℂ → ℂ}

public theorem CapJoin.reverse_same (h : CapJoin M U V x y γ η ρ) :
    Same M (backPath h.path) h.reverse.path := by
  refine h.reverse.recover ?_ midCut_in lateCut_in h.back_left h.back_middle h.back_right
  exact fun t u v => h.avoids (unitInterval.symm t)
    (mt unitInterval.symm_eq_zero.mp v) (mt unitInterval.symm_eq_one.mp u)

public theorem CapWitness.reverse (h : CapWitness M U V x y G X Y r τ) :
    CapWitness M V U y x G Y X r (backPath τ) := by
  obtain ⟨γ,η,ρ,v,k,p,e,s⟩ := h
  exact ⟨ρ,backPath η,γ,backPath v,k.reverse,p.reverse,fun t => e (unitInterval.symm t),
    (backPath_same s).trans k.reverse_same⟩

public theorem AtSides.reverse (h : AtSides X Y r τ) : AtSides Y X r (backPath τ) := by
  obtain ⟨i,j,l,u,k⟩ := h
  exact ⟨j,i,u,l,k.reverse⟩

public theorem ByEnds.reverse (h : ByEnds X Y τ) : ByEnds Y X (backPath τ) := by
  obtain ⟨r,p,q,k⟩ := h
  exact ⟨r,p,q,k.reverse⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
