module

public import MandelbrotArea.BaseShiftCanon
public import MandelbrotArea.BaseShiftOrder
public import MandelbrotArea.BaseShiftMatch
public import MandelbrotArea.BaseShiftRoll
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Unique representative of an ordered passage in one horizontal window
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

namespace Passage

/-- Every ordered class has a representative beginning in a chosen
horizontal window at its canonical start. -/
public theorem framed (E : Passage S) (cut : Idx → ℝ) :
    ∃ (i : Idx) (F : Passage S), E.related F ∧ F.start = S.side i ∧
      F.lo ∈ S.frame i (cut i) := by
  obtain ⟨i,g,d,l⟩ := E.start.canonical
  obtain ⟨G,a,b⟩ := E.carry d
  have c : E.related G := ⟨g,d,by rw [a]; rfl,by rw [b]; rfl⟩
  have e : G.start = S.side i := Side.arc_ext (by rw [a]; exact l)
  obtain ⟨n,h,-⟩ := existsUnique_add_zsmul_mem_Ico (S.width_pos i) G.lo (cut i)
  obtain ⟨F,p₀,q₀,r₀⟩ := roll e n
  exact ⟨i,F,c.trans p₀,q₀,by simpa only [r₀,Layout.frame,zsmul_eq_mul] using h⟩

public theorem framed_unique {cut : Idx → ℝ}
    (a : E.start = S.side i) (b : F.start = S.side j)
    (m : E.lo ∈ S.frame i (cut i)) (k : F.lo ∈ S.frame j (cut j))
    (c : E.related F) : i = j ∧ E = F := by
  obtain ⟨g,d,l,r⟩ := c
  have w₀ := l
  rw [a,b] at w₀
  obtain rfl := Layout.label d w₀
  obtain ⟨n,h⟩ := Layout.quantized d w₀
  exact ⟨rfl,same_lo (a.trans b.symm)
    (Layout.frame_eq k m n (translate_lo a b d l r n h)).symm⟩

end Passage

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
