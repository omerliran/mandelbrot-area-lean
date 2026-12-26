module

public import MandelbrotArea.CoreColumnOutside
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# The starting arc wins strictly against all competitors
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {X Y : Side S}
  {x y p q r s t a b u v : ℝ} {z w : ℂ} {V : Set ℝ} {h : ℝ → ℝ}

/-- At a point with a specified opposite foot it suffices to beat the
rank of that interval. Every other interval misses the radius. -/
public theorem Passage.select (E : Passage S) (h : z ∈ band 1)
    (r₀ : ‖unfoldLevel z‖ ∈ Ioo E.near E.far) (r₁ : (unfoldLevel z).re < 0)
    (k : -2 * (unfoldLevel z).re < ‖unfoldLevel z‖)
    (d : 0 < ‖unfoldLevel z‖^2 + 2*E.far*(unfoldLevel z).re + E.near*E.far) :
    E.selects z := by
  have i := E.start.into h
  have v₀ := E.start.lifted h
  have f : E.start.foot (E.start.lift z) ∈ E.finish.arc := by
    rw [Side.foot,v₀]
    exact (E.data.line E.finish.orient _).mpr r₀
  refine ⟨h,?_,?_,f⟩
  · intro Y e
    by_cases b : Y = E.finish
    · subst Y
      exact (E.data.lead i v₀).mpr d
    obtain ⟨p,q,c,o⟩ := E.start.orient.opposed Y.orient (E.start.apart Y e.symm)
    apply (o.lead i v₀).mpr
    apply lead_outside o.near_pos o.far (E.data.near_pos.trans r₀.1) k
    intro m
    apply b
    apply Side.arc_meet _ f
    rw [Side.foot,v₀]
    exact (o.line Y.orient _).mpr m
  · change (E.start.coord _).re / (E.start.coord _).im < 0
    rw [v₀]
    exact div_neg_of_neg_of_pos r₁ (unfold_up h)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
