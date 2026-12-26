module

public import MandelbrotArea.VerticalBasic
import Mathlib.Tactic.NormNum

/-!
# The lifted ends of a capped path under the identity projection
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {X Y : Side S}
  {i k : Idx} {γ η ρ : C(I,ℂ)} {v : I → ℂ}

public theorem byEnds_id (d : CapJoin S.marks (S.island i) (S.island k)
    (S.chart i 0) (S.chart k 0) γ η ρ) (l : RimLift S id S.proj η v)
    (u : LowStart X v) (w : LowFinish Y v) :
    ByEnds X Y d.path := by
  obtain ⟨X',Y',a,b,h,j,F⟩ := l.capped continuous_id (i := i) (k := k) d ⟨i,rfl⟩ ⟨k,rfl⟩
  obtain ⟨i',k',a',b',c⟩ := (F (1/4) (by norm_num)).caps
  rw [a'.unique a, b'.unique b, d.zero, d.one] at c
  have t : AtSides X' Y' (1/4) d.path := ⟨i,k,a,b,c⟩
  rw [h.unique u, j.unique w] at t
  exact t.byEnds (by norm_num) (by norm_num)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
