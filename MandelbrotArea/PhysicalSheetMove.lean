module

public import MandelbrotArea.PhysicalSheetBasic

/-!
# Changing a capped representative or lift with all inverse marks retained
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {X Y : Side S} {r : ℝ}
  {G Q R : ℂ → ℂ} {τ ξ : C(I,ℂ)}

public theorem FullClass.same (h : FullClass Q G X Y r τ)
    (e : Same (Q ⁻¹' S.marks) τ ξ) : FullClass Q G X Y r ξ := by
  obtain ⟨i,k,l,m,w⟩ := h.caps
  refine ⟨?_,?_,i,k,l,m,?_⟩
  · rw [e.zero]
    exact h.first
  · rw [e.one]
    exact h.last
  rw [e.zero,e.one]
  exact w.same e

public theorem FullClass.reverse (h : FullClass Q G X Y r τ) :
    FullClass Q G Y X r (backPath τ) := by
  obtain ⟨i,k,l,m,w⟩ := h.caps
  refine ⟨?_,?_,k,i,m,l,?_⟩
  · rw [backPath_zero]
    exact h.last
  · rw [backPath_one]
    exact h.first
  rw [backPath_zero,backPath_one]
  exact w.reverse

public theorem FullClass.mono {s : ℝ} (h : FullClass Q G X Y r τ) (p : r ≤ s) :
    FullClass Q G X Y s τ := by
  obtain ⟨i,k,l,m,w⟩ := h.caps
  exact ⟨h.first,h.last,i,k,l,m,w.change (f := id) (preimage_mono (S.pool_mono i p))
    (preimage_mono (S.pool_mono k p)) continuousOn_id (fun _ hz => hz)
    (X.lowBand_mono p) (Y.lowBand_mono p) (fun _ _ => rfl)⟩

public theorem FullClass.move {g : ℂ → ℂ} (h : FullClass Q G X Y r τ)
    (d : ClosedDeck S.proj g) (e : EqOn (R ∘ g) G disk) :
    FullClass Q R (X.move d) (Y.move d) r τ := by
  have low (Z : Side S) : MapsTo g (Z.lowBand r) ((Z.move d).lowBand r) :=
    fun _ hz => ⟨d.map.bij.mapsTo hz.1,(Z.move_height d hz.1).trans_lt hz.2⟩
  obtain ⟨i,k,l,m,w⟩ := h.caps
  exact ⟨h.first,h.last,i,k,l.move d,m.move d,w.change (Subset.refl _) (Subset.refl _)
    d.map.analytic.continuousOn d.map.bij.mapsTo (low X) (low Y) e⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
