module

public import MandelbrotArea.MatchedSideMain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Open neighborhoods for capping at the marks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {B D S : Layout Idx} {i j : Idx}
  {X Y : Side S} {α : Idx → ℝ} {ε r s t : ℝ} {f g F : ℂ → ℂ}
  {x y z : ℂ} {K L : Set ℂ}

/-- Lower part of the disk adjacent to a specified lifted end. -/
@[expose] public def Side.lowBand (X : Side S) (r : ℝ) :=
  {z ∈ disk | (X.place z).im < r}

public theorem Side.lowBand_mono (X : Side S) (e : r ≤ s) :
    X.lowBand r ⊆ X.lowBand s :=
  fun _ h => ⟨h.1,h.2.trans_le e⟩

public theorem Layout.pool_mono (S : Layout Idx) (i : Idx) (e : r ≤ s) :
    S.pool i r ⊆ S.pool i s :=
  union_subset_union (Subset.refl _) (image_mono (band_thin e))

public theorem Layout.island_pool (S : Layout Idx) (i : Idx) (r : ℝ) :
    S.island i ⊆ S.pool i r := subset_union_left

public theorem Layout.pool_chart (S : Layout Idx) (i : Idx) (p : 0 < r) (q : r < 1/2) :
    ∃ g, DiskMap g (S.pool i r) ∧ g 0 = S.chart i 0 :=
  (S.stripEnd i).disk p q (S.center_in i)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
