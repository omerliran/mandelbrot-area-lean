module

public import MandelbrotArea.EndAccessBasic
import Mathlib.Tactic.Linarith

/-!
# The upper boundary of a strip passage
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {E : Passage S} {x : ℝ} {z : ℂ}

public theorem Passage.wide_base (a : E.wide x) : x ∈ E.base := by
  apply (base_iff E.data.near_pos E.data.far_pos).mpr
  exact ⟨by linarith only [a.1,E.data.near_pos],by linarith only [a.2,Real.exp_pos (π*x)]⟩

/-- At height one the exponential is on the negative real axis.
Its radius selects the opposite interval of this passage. -/
public theorem Passage.on_lid (a : z.im = 1) (b : z.re ∈ E.base) :
    E.start.lift z ∈ E.finish.arc := by
  obtain ⟨t,h,e⟩ := unfold_lid a
  have eq : unfoldLevel z = -(‖unfoldLevel z‖:ℂ) := by
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_neg h,Complex.ofReal_neg,neg_neg]
  rw [Side.lift,unchannel,eq,E.data.line E.finish.orient,unfold_norm]
  exact (base_iff E.data.near_pos E.data.far_pos).mp b

end MandelbrotArea.Periods.Renorm.Coverage.Surface
