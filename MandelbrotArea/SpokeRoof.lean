module

public import MandelbrotArea.SpokeBasic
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
# Common connectors from a terminal disk to an interior point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {a b z w x y : ℂ} {K Z U V T : Set ℂ} {C F G : ℂ → ℂ}
  {R : ℂ → ℂ → ℂ} {t r : I} {γ : C(I,ℂ)}

/-- One choice of connectors and comparison branches common to all
pairs of good tips on this disk. -/
public structure DiskRoof (K Z : Set ℂ) where
  chart : ℂ → ℂ
  closed : ClosedChart chart K
  center_off : chart 0 ∉ Z
  finite : (spoiled chart K Z).Finite
  choice : ℂ → ℂ → ℂ
  branch : ∀ z ∈ frontier K, z ∉ spoiled chart K Z → HasBranches Z (spoke chart z) choice

namespace DiskRoof

@[expose] public def good (d : DiskRoof K Z) (z : ℂ) :=
  z ∈ frontier K ∧ z ∉ spoiled d.chart K Z

@[expose] public def join (d : DiskRoof K Z) (z w : ℂ) :=
  spoke d.chart z ∪ spoke d.chart w

public theorem sub (d : DiskRoof K Z) (u : d.good z) : spoke d.chart z ⊆ K :=
  d.closed.spoke_sub (d.closed.compact.isClosed.frontier_subset u.1)

public theorem tip (d : DiskRoof K Z) (u : d.good z) : z ∈ spoke d.chart z :=
  d.closed.spoke_tip (d.closed.compact.isClosed.frontier_subset u.1)

public theorem path (d : DiskRoof K Z) (u : d.good z) : IsPathConnected (spoke d.chart z) :=
  d.closed.spoke_path (d.closed.compact.isClosed.frontier_subset u.1)

public theorem compact (d : DiskRoof K Z) (u : d.good z) : IsCompact (spoke d.chart z) :=
  d.closed.spoke_compact (d.closed.compact.isClosed.frontier_subset u.1)

public theorem piece_off (d : DiskRoof K Z) (u : d.good z) : Disjoint (spoke d.chart z) Z :=
  spoke_off u.1 u.2

public theorem join_sub (d : DiskRoof K Z) (u : d.good z) (v : d.good w) : d.join z w ⊆ K :=
  union_subset (d.sub u) (d.sub v)

public theorem join_off (d : DiskRoof K Z) (u : d.good z) (v : d.good w) :
    Disjoint (d.join z w) Z :=
  disjoint_union_left.mpr ⟨d.piece_off u,d.piece_off v⟩

public theorem join_compact (d : DiskRoof K Z) (u : d.good z) (v : d.good w) :
    IsCompact (d.join z w) :=
  (d.compact u).union (d.compact v)

end DiskRoof

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
