module

public import MandelbrotArea.CoreColumnArea
public import MandelbrotArea.CoreColumnPrimitive
public import MandelbrotArea.CoreColumnRadius
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Area of each long column in the strip
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {X Y : Side S}
  {x y p q r s t a b u v : ℝ} {z w : ℂ} {V : Set ℝ} {h : ℝ → ℝ}

public theorem column_meas (p q : ℝ) : MeasurableSet (column p q) :=
  above_meas measurableSet_Ioo (roof_cont p q)

public theorem column_volume (i : 0 < p) (j : p < q) :
    π^2 * volume.real (column p q) = (q-p)/(q+p) := by
  have c : IntegrableOn (roof p q) (baseSpan p q) :=
    (roof_cont p q).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [column,above_area (V := baseSpan p q) measurableSet_Ioo measure_Ioo_lt_top.ne c
    (fun x _ => (roof_pos i (i.trans j) x).le)]
  exact roof_integral i j

public theorem Passage.column_cost (E : Passage S) (a : 2 < E.span) :
    99/100 < π^2 * volume.real (column E.near E.far) := by
  rw [column_volume E.data.near_pos E.data.far]
  exact ratio_large E.data.near_pos (E.data.near_pos.trans E.data.far) a

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
