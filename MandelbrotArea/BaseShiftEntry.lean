module

public import MandelbrotArea.BaseShiftFrame
public import MandelbrotArea.BaseShiftSeams
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Exactly one occurrence for each direction of every long passage
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {X Y : Side S}
  {x y p q r s t a b u v : ℝ} {z w : ℂ} {V : Set ℝ} {h : ℝ → ℝ}
  {U W : Set ℂ} {f : ℂ → ℂ} {Λ : Type}
  {i j : Idx} {g : ℂ → ℂ} {n : ℤ}

/-- A passage normalized with respect to the chosen cuts. -/
public structure Entry (S : Layout Idx) where
  label : Idx
  route : Passage S
  anchored : route.start = S.side label
  located : route.lo ∈ S.frame label (S.seam label)

namespace Entry

public theorem exists_of (E : Passage S) : ∃ T : Entry S, E.related T.route := by
  obtain ⟨i,F,h,a,b⟩ := E.framed S.seam
  exact ⟨⟨i,F,a,b⟩,h⟩

public theorem unique {A B : Entry S} (e : A.route.related B.route) : A = B := by
  obtain ⟨i,E,a,b⟩ := A
  obtain ⟨j,F,c,d⟩ := B
  obtain ⟨rfl,rfl⟩ := Passage.framed_unique (cut := S.seam) a c b d e
  rfl

public theorem contained (A : Entry S) : A.route.base ⊆ S.frame A.label (S.seam A.label) :=
  Passage.base_in A.anchored (S.clear_seam _) A.located

end Entry

namespace Lane

/-- One occurrence for each direction of every long passage. -/
@[expose] public def station (k : Lane S × Bool) : Entry S :=
  (Entry.exists_of (oriented k)).choose

public theorem located (k : Lane S × Bool) : (oriented k).related (station k).route :=
  (Entry.exists_of (oriented k)).choose_spec

public theorem station_span (k : Lane S × Bool) : (station k).route.span = k.1.rep.span :=
  (Passage.span_eq (located k)).symm.trans (Passage.direct_span _ _)

public theorem station_sep {a b : Lane S × Bool} (d : a ≠ b) :
    (station a).route ≠ (station b).route := by
  intro e
  apply distinct S d
  have l := located a
  rw [e] at l
  exact l.trans (located b).symm

public theorem station_all (T : Entry S) (h : 2 < T.route.span) :
    ∃ k : Lane S × Bool, T = station k := by
  obtain ⟨k,b⟩ := exhaustive _ h
  exact ⟨k,Entry.unique (b.trans (located k))⟩

end Lane

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
