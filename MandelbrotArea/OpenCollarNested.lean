module

public import MandelbrotArea.OpenCollarBasic

/-!
# Enlargement of physical and lifted collars under inclusion
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {B D : Layout Idx} {α : Idx → ℝ} {ε r : ℝ} {F : ℂ → ℂ}

public theorem ThinEnds.pool [Fintype Idx] (h : ThinEnds B D α ε)
    (i : Idx) (p : 0 < r) (u : r ≤ 1) : B.pool i r ⊆ D.pool i (r+ε) := by
  refine union_subset ((h.fit i).trans (D.pool_mono i
    ((h.le i).trans (le_add_of_nonneg_left p.le)))) ?_
  obtain ⟨f,d,w⟩ := h.window i
  rintro _ ⟨z,hz,rfl⟩
  have m := band_thin u hz
  refine Or.inr ⟨f z,⟨(d.into m).1,?_⟩,d.over z m⟩
  rw [add_comm r]
  exact (w.upper m).trans (add_lt_add_of_le_of_lt (h.le i) hz.2)

public theorem Aligned.low {X : Side B} {Y : Side D} (h : Aligned F ε X Y)
    (m : MapsTo F disk disk) (r : ℝ) : MapsTo F (X.lowBand r) (Y.lowBand (r+ε)) := by
  intro z hz
  refine ⟨m hz.1,?_⟩
  exact (sub_le_iff_le_add'.mp (abs_le.mp (h z hz.1)).2).trans_lt
    (add_lt_add_of_lt_of_le hz.2 le_rfl)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
