module

public import MandelbrotArea.PunctureTrace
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
# A two step deformation for the retained part of the rectangle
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

/-- Take the complete bottom together with a selected family of closed
verticals. This need not be an open set or a closed one. -/
@[expose] public def Passage.retained (E : Passage S) (J : Set ℝ) :=
  {z ∈ E.box | z.im = 0 ∨ z.re ∈ J}

@[expose] public def Passage.physical (E : Passage S) (J : Set ℝ) :=
  E.start.chart '' E.retained J

public theorem Passage.retained_sub (E : Passage S) (J : Set ℝ) :
    E.retained J ⊆ E.box := fun _ m => m.1

public theorem Passage.retained_floor (h : s ∈ E.baseInterval) (J : Set ℝ) :
    xy (s,0) ∈ E.retained J :=
  ⟨leaf_box h (left_mem_Icc.mpr zero_le_one),Or.inl (xy_im _)⟩

public theorem Passage.retained_leaf (h : s ∈ E.baseInterval) (e : s ∈ J)
    (q : r ∈ Icc (0:ℝ) 1) : xy (s,r) ∈ E.retained J :=
  ⟨leaf_box h q,Or.inr (by rwa [xy_re])⟩

public theorem Passage.floor_physical (E : Passage S) (J : Set ℝ) :
    E.floorSet ⊆ E.physical J := by
  rintro _ ⟨s,h,rfl⟩
  exact ⟨_,retained_floor h J,rfl⟩

public theorem Passage.leaf_physical (h : s ∈ E.baseInterval) (e : s ∈ J) :
    MapsTo (E.leaf s) (Icc 0 1) (E.physical J) :=
  fun _ q => ⟨_,retained_leaf h e q,rfl⟩

/-- First move horizontally from a fixed starting point to the foot
of the vertical, and then advance to its given height. -/
@[expose] public def acrossFloor (s : ℝ) (p : I × ℂ) :=
  xy ((1-p.1.val)*s + p.1.val*p.2.re,0)

@[expose] public def riseFromFloor (p : I × ℂ) :=
  xy (p.2.re,p.1.val*p.2.im)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
