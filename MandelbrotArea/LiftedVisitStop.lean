module

public import MandelbrotArea.LiftedVisitBasic

/-!
# Avoidance before the first visit to a lifted island
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {U T Y : Set ℂ} {x : ℂ} {n : ℕ} {i : Idx}
  {s t u v α β r : ℝ}

public theorem FirstOn.before_disjoint (h : FirstOn E G J T s t) (p : r < t) :
    Disjoint (E.rise G s '' Icc 0 r) T := by
  apply disjoint_left.mpr
  rintro _ ⟨a, ha, rfl⟩
  exact h.before a ⟨ha.1, ha.2.trans_lt p⟩

public theorem LiftedLane.distinct (d : LiftedLane E B x n U P G F J i Y)
    (l : T ∈ B.lifted P) (h : FirstOn E G J T s t) : Disjoint T Y := by
  apply d.layout.disjoint l d.start.lifted
  rintro rfl
  exact h.before 0 ⟨le_rfl, h.time.1⟩ (d.start.feet (d.sub h.good))

public theorem FirstOn.short_away (l : FirstOn E G J T α u) (r : FirstOn E G J T β v) :
    Disjoint (E.shortRails G α β u v) T := by
  apply disjoint_left.mpr
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
  · exact l.before a ha
  · exact r.before b hb

end MandelbrotArea.Periods.Renorm.Coverage.Surface
