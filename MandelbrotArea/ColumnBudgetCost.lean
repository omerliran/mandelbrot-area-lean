module

public import MandelbrotArea.ColumnBudgetMeasure
public import MandelbrotArea.ColumnBudgetPull
public import MandelbrotArea.ColumnBudgetBound
public import MandelbrotArea.ColumnBudgetPatch
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Minimum hyperbolic area of one passage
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

/-- Any measurable part of the strip that embeds in the core carries
at least the area predicted by the minimum strip density. -/
public theorem Side.charge [Fintype Idx] (X : Side S) (m : MeasurableSet U)
    (b : U ⊆ band 1) (j : InjOn X.chart U) (c : X.chart '' U ⊆ S.core) :
    π^2 * volume.real U ≤ S.mass (X.chart '' U) := by
  rw [X.mass_eq m b j]
  exact band_mass b (X.integrable m b j c) m

public theorem Passage.patch_meas (E : Passage S) : MeasurableSet E.patch :=
  E.start.image_meas (column_meas _ _) E.column_in E.column_inj

public theorem Passage.patch_cost [Fintype Idx] (E : Passage S) (d : 2 < E.span) :
    99/100 < S.mass E.patch :=
  (E.column_cost d).trans_le (E.start.charge (column_meas _ _) E.column_in E.column_inj E.patch_in)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
