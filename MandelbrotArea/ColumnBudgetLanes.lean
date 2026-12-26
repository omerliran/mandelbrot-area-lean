module

public import MandelbrotArea.ColumnBudgetCount
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# All long passages modulo deck action and reversal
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

namespace Passage

public theorem paired.symm (e : E.paired F) : F.paired E := by
  rcases e with e|e
  · exact Or.inl e.symm
  · exact Or.inr (by simpa only [flip_flip] using e.symm.flip)

public theorem paired.trans {G : Passage S} (e : E.paired F) (f : F.paired G) :
    E.paired G := by
  rcases e with e|e <;> rcases f with f|f
  · exact Or.inl (e.trans f)
  · exact Or.inr (e.trans f)
  · exact Or.inr (e.trans f.flip)
  · exact Or.inl (by simpa only [flip_flip] using e.trans f.flip)

@[expose] public def longEquiv (S : Layout Idx) :
    Setoid {E : Passage S // 2 < E.span} where
  r a b := a.val.paired b.val
  iseqv := ⟨fun a => Or.inl a.val.related_refl, fun h => paired.symm h,
    fun h k => paired.trans h k⟩

end Passage

/-- Unoriented deck classes with span greater than two. -/
@[expose] public def Lane (S : Layout Idx) := Quotient (Passage.longEquiv S)

namespace Lane

@[expose] public def rep (i : Lane S) : Passage S :=
  (Quotient.out (s := Passage.longEquiv S) i).val

public theorem long (i : Lane S) : 2 < i.rep.span :=
  (Quotient.out (s := Passage.longEquiv S) i).property

public theorem separate (S : Layout Idx) : Pairwise fun i j : Lane S => ¬ i.rep.paired j.rep := by
  intro i j n e
  apply n
  have f := Quotient.sound (s := Passage.longEquiv S)
    (a := Quotient.out (s := Passage.longEquiv S) i)
    (b := Quotient.out (s := Passage.longEquiv S) j) e
  exact (Quotient.out_eq (s := Passage.longEquiv S) i).symm.trans
    (f.trans (Quotient.out_eq (s := Passage.longEquiv S) j))

@[expose] public def oriented (i : Lane S × Bool) := i.1.rep.direct i.2

public theorem exhaustive (e : Passage S) (h : 2 < e.span) :
    ∃ i : Lane S × Bool, e.related (oriented i) := by
  let i : Lane S := Quotient.mk (Passage.longEquiv S) ⟨e,h⟩
  have a : i.rep.paired e := Quotient.mk_out (s := Passage.longEquiv S) ⟨e,h⟩
  rcases a.symm with b|b
  · exact ⟨(i,false),b⟩
  · exact ⟨(i,true),b⟩

public theorem distinct (S : Layout Idx) :
    Pairwise fun i j : Lane S × Bool => ¬ (oriented i).related (oriented j) :=
  Passage.direct_apart rep (separate S)

end Lane

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
