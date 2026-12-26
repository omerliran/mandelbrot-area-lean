module

public import MandelbrotArea.BaseShiftOrder
public import MandelbrotArea.BaseShiftRoll
public import MandelbrotArea.BaseShiftLabel
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Cutting a period at a left endpoint never splits an interval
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

/-- Both ends of a period window avoid all open opposite intervals. -/
@[expose] public def Layout.clear (S : Layout Idx) (i : Idx) (s : ℝ) : Prop :=
  ∀ E : Passage S, E.start = S.side i → s ∉ E.base ∧ s + S.width i ∉ E.base

public theorem Layout.exists_clear (S : Layout Idx) (i : Idx) :
    ∃ s, S.clear i s := by
  obtain ⟨j,h,-⟩ := S.collars.third i i
  have d : (S.side i).arc ≠ (S.side j).arc :=
    fun e => h (Layout.label_eq (Side.arc_ext e))
  obtain ⟨E,k,-⟩ := (S.side i).join (S.side j) d
  obtain ⟨F,-,b,c⟩ := Passage.roll k 1
  rw [Int.cast_one,one_mul] at c
  exact ⟨E.lo,fun G a => ⟨Passage.endpoint (a.trans k.symm),
    c ▸ Passage.endpoint (a.trans b.symm)⟩⟩

@[expose] public def Layout.seam (S : Layout Idx) (i : Idx) := (S.exists_clear i).choose

public theorem Layout.clear_seam (S : Layout Idx) (i : Idx) :
    S.clear i (S.seam i) := (S.exists_clear i).choose_spec

public theorem Passage.lo_in (a : E.start = S.side i) (k : S.clear i s)
    (u₀ : x ∈ E.base) (v₀ : x ∈ S.frame i s) : E.lo ∈ S.frame i s := by
  refine ⟨le_of_not_gt fun h => ?_, u₀.1.trans v₀.2⟩
  exact (k E a).1 ⟨h,v₀.1.trans_lt u₀.2⟩

public theorem Passage.base_in (a : E.start = S.side i) (k : S.clear i s)
    (u₀ : E.lo ∈ S.frame i s) : E.base ⊆ S.frame i s := by
  intro y h
  refine ⟨u₀.1.trans h.1.le,lt_of_not_ge fun b => ?_⟩
  exact (k E a).2 ⟨u₀.2,b.trans_lt h.2⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
