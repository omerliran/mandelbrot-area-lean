module

public import MandelbrotArea.HitGapMain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Buffers on arbitrary subsets of a real base
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {U V W J K T : Set ℝ} {a b x y s r t : ℝ} {h : ℕ}
  {Idx : Type} {A B : Layout Idx} {E : Passage A}
  {G P : ℂ → ℂ} {Y Z : Set ℂ}

/-- Positions with two separated buffers, each of outer length ten.
The base set need not be measurable and the position itself need not
belong to that set. -/
@[expose] public def bufferedBase (V : Set ℝ) :=
  {s | ∃ a b, a < s ∧ s < b ∧ volume.real (V ∩ Iic a) = 10 ∧
    volume.real (V ∩ Ici b) = 10}

/-- All bases with a short first visit to the specified component. -/
@[expose] public def Passage.earlyBase (E : Passage A) (B : Layout Idx)
    (P G : ℂ → ℂ) (J : Set ℝ) (h : ℕ) (Y : Set ℂ) :=
  {s | ∃ t, EarlyHit E B P G J h Y s t}

public theorem Passage.earlyBase_sub :
    E.earlyBase B P G J h Y ⊆ J := by
  rintro _ ⟨_,q⟩
  exact q.first.good

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
