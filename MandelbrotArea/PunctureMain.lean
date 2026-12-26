module

public import MandelbrotArea.PunctureCut
public import MandelbrotArea.PunctureConnect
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
# A holomorphic projection onto the punctured target ball
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open Visits.Rescaling.Span
variable {a b x y z w : ℂ} {K U V Z H D : Set ℂ} {P Q F G g : ℂ → ℂ}
  {R r : ℝ} {X : Type} [TopologicalSpace X] {S : Set X} {f h : X → ℂ} {v : X}

public theorem radialCut_maps (p : 0 < R) (b : V ⊆ ball 0 R)
    (l : R ≤ r) (u : r < 2*R) : MapsTo (radialCut r) Vᶜ (punctured V R) := by
  intro z h
  have m := p.trans_le l
  have w := radialCut_norm m z
  refine ⟨mem_ball_zero_iff.mpr ((w.trans_le (min_le_left _ _)).trans_lt u),?_⟩
  intro i
  rcases le_total ‖z‖ r with e|e
  · rw [radialCut_fix m e] at i
    exact h i
  rw [min_eq_left e] at w
  exact (mem_ball_zero_iff.mp (b i)).not_ge (l.trans w.ge)

/-- Two prescribed points can be kept fixed while moving the entire
punctured plane into the larger punctured ball. -/
public theorem punctured_connected (p : 0 < R) (k : V.Finite) (b : V ⊆ ball 0 R) :
    IsPreconnected (punctured V R) := by
  apply isPreconnected_of_forall_pair
  intro x h y i
  let r := max R (max ‖x‖ ‖y‖)
  have l : R ≤ r := le_max_left _ _
  have u : r < 2*R := max_lt (by linarith)
    (max_lt (mem_ball_zero_iff.mp h.1) (mem_ball_zero_iff.mp i.1))
  have j := p.trans_le l
  exact ⟨radialCut r '' Vᶜ,(radialCut_maps p b l u).image_subset,
    ⟨x,h.2,radialCut_fix j (le_max_of_le_right (le_max_left _ _))⟩,
    ⟨y,i.2,radialCut_fix j (le_max_of_le_right (le_max_right _ _))⟩,
    (finiteOff_connected k).image _ (radialCut_cont j).continuousOn⟩

public theorem punctured_projection (p : 0 < R) (k : V.Finite) (b : V ⊆ ball 0 R) :
    ∃ P, Projection (punctured V R) P := by
  obtain ⟨_,t⟩ := punctured_point p b
  obtain ⟨P,d,_⟩ := disk_projection (punctured_open _ _ k) (punctured_connected p k b)
    (punctured_outside p V) t
  exact ⟨P,d⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
