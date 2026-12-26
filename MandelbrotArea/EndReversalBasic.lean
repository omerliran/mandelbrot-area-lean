module

public import MandelbrotArea.CapClockMain
public import MandelbrotArea.CorePassageFree
public import MandelbrotArea.FiniteExteriorCycles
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
# The two seam positions after reversing a capped path
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {M U V : Set ℂ} {x y : ℂ} {γ η ρ τ α β ξ : C(I,ℂ)} {a b s t : I}
  {Idx : Type} {S : Layout Idx} {X Y : Side S} {r : ℝ} {f g G : ℂ → ℂ}

/-- One half and three quarters, the seam positions after reversal. -/
@[expose] public def midCut : I := ⟨1/2,by constructor <;> norm_num⟩
@[expose] public def lateCut : I := ⟨3/4,by constructor <;> norm_num⟩

public theorem midCut_in : midCut ∈ Ioo (0:I) 1 := by
  constructor
  · change (0:ℝ) < 1/2
    norm_num
  change (1:ℝ)/2 < 1
  norm_num

public theorem lateCut_in : lateCut ∈ Ioo (0:I) 1 := by
  constructor
  · change (0:ℝ) < 3/4
    norm_num
  change (3:ℝ)/4 < 1
  norm_num

public theorem CapJoin.reverse (h : CapJoin M U V x y γ η ρ) :
    CapJoin M V U y x ρ (backPath η) γ :=
  ⟨h.last,h.first,h.finish.trans (backPath_zero η).symm,h.start.trans (backPath_one η).symm,
    fun t => h.miss (unitInterval.symm t)⟩

public theorem LowTips.reverse {v : C(I,ℂ)} (h : LowTips X Y r v) :
    LowTips Y X r (backPath v) := by
  exact ⟨by rw [backPath_zero]; exact h.right,by rw [backPath_one]; exact h.left,
    fun t => h.inside (unitInterval.symm t)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
