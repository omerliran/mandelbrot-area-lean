module

public import MandelbrotArea.LaneDeformMain
public import MandelbrotArea.PhysicalSheetUnique
public import MandelbrotArea.CoverMetricBasic
public import MandelbrotArea.LittleFilled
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
# An analytic sheet over the punctured cover
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {l : Lane S}
  {a x y z w : ℂ} {K U V Z T : Set ℂ} {P Q F G g : ℂ → ℂ}
  {R r s u : ℝ} {J : Set ℝ} {t : I}
  {j n k : ℕ} {H : ℂ → ℂ} {X : Type} [TopologicalSpace X]
  {A : Set X} {f h : X → ℂ} {v : X}

/-- A holomorphic lift of the projection through the raw iterate. -/
public structure RawSheet (x : ℂ) (n : ℕ) (P F : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ F disk
  over : ∀ z ∈ disk, (quad x)^[n] (F z) = P z

public theorem RawSheet.clear (d : RawSheet x n P F) (q : Projection U P)
    (m : Disjoint U (rawPost x n)) (i : z ∈ disk) : F z ∉ rawBad x n := by
  rw [rawBad,mem_preimage,d.over z i]
  exact disjoint_left.mp m (q.into i)

public theorem RawSheet.point (d : RawSheet x n P F) (q : Projection U P)
    (m : Disjoint U (rawPost x n)) (i : z ∈ disk) :
    deriv ((quad x)^[n]) (F z) ≠ 0 := rawBad_regular (d.clear q m i)

public theorem rawPost_mono (x : ℂ) (p : j ≤ n) : rawPost x j ⊆ rawPost x n :=
  image_mono (Ioc_subset_Ioc_right p)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
