module

public import MandelbrotArea.RailAvoidRaw
public import MandelbrotArea.LaneSquareUnit
public import MandelbrotArea.ClosedChartCenter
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
# Radial connectors avoiding finitely many punctures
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

/-- The radial connector at a rim tip, in a chart whose center may
differ from the original disk mark. -/
@[expose] public def spoke (C : ℂ → ℂ) (z : ℂ) : Set ℂ :=
  range (fun t : I => C (closedCoord C z t))

public theorem ClosedChart.spoke_range (d : ClosedChart C K) (m : z ∈ K) :
    spoke C z = range (d.radiusPath m) := rfl

public theorem spoke_center (C : ℂ → ℂ) (z : ℂ) : C 0 ∈ spoke C z :=
  ⟨0,by simp [closedCoord]⟩

public theorem ClosedChart.spoke_tip (d : ClosedChart C K) (m : z ∈ K) : z ∈ spoke C z :=
  ⟨1,by simpa [closedCoord] using (invFunOn_pos (d.bij.surjOn m)).2⟩

public theorem ClosedChart.spoke_sub (d : ClosedChart C K) (m : z ∈ K) : spoke C z ⊆ K := by
  rintro _ ⟨t,rfl⟩
  exact d.bij.mapsTo (d.coord_mem m t)

public theorem ClosedChart.spoke_compact (d : ClosedChart C K) (m : z ∈ K) :
    IsCompact (spoke C z) :=
  isCompact_range (d.radiusPath m).continuous

public theorem ClosedChart.spoke_path (d : ClosedChart C K) (m : z ∈ K) :
    IsPathConnected (spoke C z) := by
  let _ : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,left_mem_Icc.mpr zero_le_one⟩)
  exact isPathConnected_range (d.radiusPath m).continuous

/-- Exclude tips, not complete verticals crossing the interiors of the
radial connectors. -/
@[expose] public def spoiled (C : ℂ → ℂ) (K Z : Set ℂ) :=
  {z ∈ frontier K | ¬ Disjoint (spoke C z) Z}

public theorem spoke_off (m : z ∈ frontier K) (n : z ∉ spoiled C K Z) :
    Disjoint (spoke C z) Z := by
  by_contra e
  exact n ⟨m,e⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
