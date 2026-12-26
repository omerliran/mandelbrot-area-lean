module

public import MandelbrotArea.EndAccessEdge
public import MandelbrotArea.EndAccessTouch
public import MandelbrotArea.EndAccessSide
public import MandelbrotArea.EndAccessLift
public import MandelbrotArea.EndAccessLid
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Ray.Dynamics.Multiple
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import MandelbrotArea.StripCollarWind

/-!
# Pulling neighborhoods to the two ends of a passage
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
  {i j : Idx} {g : ℂ → ℂ} {n : ℤ}
  {k l : Lane S × Bool} {A B : Entry S}
  {G : Passage S}
  {P C H : ℂ → ℂ} {R ε : ℝ} {Z : Set ℂ} {L₀ R₀ : ℂ}

namespace Passage

/-- Include both horizontal faces, retaining strict horizontal padding. -/
@[expose] public def withRims (E : Passage S) :=
  {z : ℂ | z ∈ fullBand ∧ E.wide z.re}

public theorem on_arc (m : z ∈ E.withRims) (k : z ∉ band 1) :
    ∃ Y : Side S, E.start.lift z ∈ Y.arc := by
  rcases (full_cases m.1).resolve_left k with h|h
  · exact ⟨E.start,E.start.orient.from_axis h⟩
  · exact ⟨E.finish,on_lid h (wide_base m.2)⟩

public theorem interior_iff (m : z ∈ E.withRims) :
    E.start.chart z ∈ S.region ↔ z ∈ band 1 := by
  refine ⟨fun c => ?_,fun b => (E.start.orient.onto S.cover).le (mem_image_of_mem _ b)⟩
  by_contra k
  obtain ⟨_,p₀⟩ := on_arc m k
  exact Side.rim_missing p₀ c

public theorem from_end (m : z ∈ E.withRims) (k : z ∉ band 1) :
    Reached S.region E.start.chart (band 1) z := by
  obtain ⟨_,h⟩ := on_arc m k
  exact (Side.rim_reached h).pull (E.start.lift_reg m.1)
    (E.start.lift_simple m.1) (E.start.lift_side m.1)

end Passage

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
