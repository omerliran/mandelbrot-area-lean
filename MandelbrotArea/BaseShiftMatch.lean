module

public import MandelbrotArea.BaseShiftReady
public import MandelbrotArea.BaseShiftLabel
public import MandelbrotArea.BaseShiftPeriod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Injectivity within one period at any winning point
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

public theorem Layout.ready_eq (m : (S.side i).ready z) (k : (S.side j).ready w)
    (e : (S.side i).chart z = (S.side j).chart w) : i = j := by
  obtain ⟨_,d,l,-⟩ := Side.ready_match m k e
  exact Layout.label d l

public theorem Layout.ready_inj (m : (S.side i).ready z) (k : (S.side i).ready w)
    (a : z.re ∈ S.frame i s) (b : w.re ∈ S.frame i s)
    (e : (S.side i).chart z = (S.side i).chart w) : z = w := by
  obtain ⟨g,d,l,q⟩ := Side.ready_match m k e
  obtain ⟨n,t₀⟩ := Layout.quantized d l
  have r := t₀ _ ((S.side i).into m.1)
  rw [q,Side.placed _ k.1,Side.placed _ m.1] at r
  have v₀ : w.re = z.re + n * S.width i := by
    simpa using congrArg Complex.re r
  exact Complex.ext (Layout.frame_eq b a n v₀).symm (by simpa using congrArg Complex.im r.symm)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
