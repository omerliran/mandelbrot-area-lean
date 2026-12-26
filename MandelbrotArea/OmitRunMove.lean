module

public import MandelbrotArea.OmitRunBasic

/-!
# Normalizing a physical passage at its canonical starting side
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {i : Idx} {X Y : Side S}
  {Q G : ℂ → ℂ} {r : ℝ} {τ : C(I,ℂ)}

public theorem FullClass.normalize (v : FullClass Q G X Y r τ)
    (h : PhysicalSheet S Q G) (e : X.atLabel i) (l : X ≠ Y) :
    ∃ (E : Passage S) (H : ℂ → ℂ), E.start = S.side i ∧ PhysicalSheet S Q H ∧
      FullClass Q H E.start E.finish r τ := by
  obtain ⟨g, d, a⟩ := e
  obtain ⟨f, c, inv⟩ := d.inverse
  have ne : (X.move d).arc ≠ (Y.move d).arc :=
    fun t => l (Side.arc_ext ((d.closed.injOn.image_eq_image_iff X.bound Y.bound).mp t))
  obtain ⟨E, start, finish⟩ := (X.move d).join (Y.move d) ne
  refine ⟨E, G ∘ f, start.trans (Side.arc_ext a), h.predeck c, ?_⟩
  rw [start, finish]
  exact v.move d (fun _ p => congrArg G (inv.1 (ball_subset_closedBall p)))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
