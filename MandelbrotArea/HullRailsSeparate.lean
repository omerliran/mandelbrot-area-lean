module

public import MandelbrotArea.HullRailsBasic

/-!
# Separation of a middle vertical from both stopped rails
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {E : Passage S}
  {J : Set ℝ} {a b r s t u v : ℝ} {x : ℂ}
  {F G P : ℂ → ℂ} {n : ℕ} {T : Set ℂ}

public theorem Recovered.rise_inj (d : Recovered x n P (E.physical J) G F)
    (m : J ⊆ E.baseInterval) (i : s ∈ J) (j : r ∈ J)
    (l : t ∈ Icc (0:ℝ) 1) (p : u ∈ Icc (0:ℝ) 1)
    (e : E.rise G s t = E.rise G r u) : s = r ∧ t = u :=
  Passage.leaf_joint (m i) (m j) l p
    (d.inj (Passage.leaf_physical (m i) i l) (Passage.leaf_physical (m j) j p) e)

public theorem Flanks.misses_middle (h : Flanks E G J T a b u v)
    (d : Recovered x n P (E.physical J) G F) (m : J ⊆ E.baseInterval)
    (i : s ∈ J) (e : s ∈ Ioo a b) :
    Disjoint (E.rise G s '' Icc 0 1) (E.rails G a b u v) := by
  apply disjoint_left.mpr
  rintro _ ⟨t, ht, rfl⟩ (⟨r, hr, eq⟩ | ⟨r, hr, eq⟩)
  · exact e.1.ne (d.rise_inj m h.left i (Icc_subset_Icc_right h.first.2 hr) ht eq).1
  · exact e.2.ne' (d.rise_inj m h.right i (Icc_subset_Icc_right h.last.2 hr) ht eq).1

end MandelbrotArea.Periods.Renorm.Coverage.Surface
