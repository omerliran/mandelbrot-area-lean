module

public import MandelbrotArea.BaseShiftEntry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Buffered intervals and horizontal gaps within the chosen periods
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
  {k l : Lane S × Bool} {A B : Entry S}

/-- The buffered interval belongs to just one period window. -/
@[expose] public def Entry.piece (A : Entry S) (i : Idx) : Set ℝ :=
  if i = A.label then A.route.middle else ∅

@[expose] public def Layout.kept (S : Layout Idx) (i : Idx) : Set ℝ :=
  ⋃ k : Lane S × Bool, (Lane.station k).piece i

@[expose] public def Layout.gap (S : Layout Idx) (i : Idx) : Set ℝ :=
  S.frame i (S.seam i) \ S.kept i

/-- The flat region used to measure the horizontal cost of these gaps. -/
@[expose] public def gapHeight := Real.exp (-π) / (2*π)

@[expose] public def Layout.flat (S : Layout Idx) (i : Idx) :=
  above (S.gap i) (fun _ => gapHeight)

@[expose] public def Layout.gapPatch (S : Layout Idx) (i : Idx) :=
  (S.side i).chart '' S.flat i

public theorem gapHeight_pos : 0 < gapHeight := by
  unfold gapHeight
  positivity

public theorem gapHeight_id : π * gapHeight = Real.exp (-π)/2 := by
  unfold gapHeight
  field_simp

public theorem Lane.middle_pos (k : Lane S × Bool) :
    (Lane.station k).route.lo + 1 < (Lane.station k).route.hi - 1 := by
  have h : 2 < (Lane.station k).route.span := (Lane.station_span k).symm ▸ k.1.long
  rw [Passage.span_log] at h
  linarith only [h]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
