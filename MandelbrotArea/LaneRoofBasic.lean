module

public import MandelbrotArea.SpokeMain
public import MandelbrotArea.VerticalGapStage
public import MandelbrotArea.LaneSquareJoint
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
# Good verticals in a closed lane rectangle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {l : Lane S}
  {a b z w : ℂ} {M N K U V : Set ℂ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {Z T : Set ℂ} {C R : ℂ → ℂ → ℂ} {s r t y : ℝ}
  {L : ℝ → ℂ} {cL : ContinuousOn L (Icc 0 1)}
  {α β α' β' : ℝ} {ω ω' : List C(I,ℂ)}
  {F : ∀ b ∈ M, DiskRoof (D b) Z}

/-- Keep every point of the bottom, even below an excluded vertical. -/
@[expose] public def Passage.floorSet (E : Passage S) :=
  (fun s => E.leaf s 0) '' E.baseInterval

/-- Remove from the open middle just the verticals hitting an indicated
exceptional point at some closed time. -/
@[expose] public def Passage.trimmed (E : Passage S) (T : Set ℂ) :=
  {s ∈ E.middle | ∀ t ∈ Icc (0:ℝ) 1, E.leaf s t ∉ T}

public theorem Passage.trimmed_base (h : s ∈ E.trimmed T) : s ∈ E.baseInterval :=
  Ioo_subset_Icc_self h.1

/-- Work with one common finite exceptional set for all possible stops. -/
@[expose] public def roofExceptions (F : ∀ b ∈ M, DiskRoof (D b) Z) :=
  Z ∪ ⋃ b, ⋃ h : b ∈ M, spoiled (F b h).chart (D b) Z

public theorem DiskFrames.roofs (f : DiskFrames N D χ) (p : M ⊆ N) (k : Z.Finite) :
    Nonempty (∀ b ∈ M, DiskRoof (D b) Z) :=
  ⟨fun b h => Classical.choice ((f.chart b (p h)).roof k)⟩

public theorem Passage.leaf_joint (u : s ∈ E.baseInterval) (v : r ∈ E.baseInterval)
    (i : t ∈ Icc (0:ℝ) 1) (j : y ∈ Icc (0:ℝ) 1)
    (e : E.leaf s t = E.leaf r y) : s = r ∧ t = y := by
  have g := E.box_inj (leaf_box u i) (leaf_box v j) e
  exact ⟨by simpa only [xy_re] using congrArg Complex.re g,
    by simpa only [xy_im] using congrArg Complex.im g⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
