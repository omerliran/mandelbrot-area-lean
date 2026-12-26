module

public import MandelbrotArea.StripBarrierTurn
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
# A two-sided width estimate for nested exteriors
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {B D S : Layout Idx} {i j : Idx} {X Y : Side S}
  {a b c p q ε δ : ℝ} {α : Idx → ℝ} {f g F : ℂ → ℂ} {x y z : ℂ} {n : ℤ}
/-- A single turn in either strip is precisely one turn in the
other. The height bounds hold simultaneously on the entire strip. -/
public theorem ThinEnds.window [Fintype Idx] (h : ThinEnds B D α ε) (i : Idx) :
    ∃ f, LowMatch B D i (α i) f ∧
      StripWindow f (B.width i) (D.width i) (α i) (1-ε) := by
  have a := h.le i
  have u := h.small
  obtain ⟨f,n,d,g,k,q⟩ := h.full_strip i
  have w : StripWindow f (B.width i) (n*D.width i) (α i) (1-ε) :=
    ⟨g,k,d.into,h.pos i,by linarith,sub_lt_self _ ((h.pos i).trans_le a),d.low,q⟩
  rw [d.one_turn (a.trans_lt u) (by linarith : 3/4 < 1-ε) w,Int.cast_one,one_mul] at w
  exact ⟨f,d,w⟩

/-- Width loss in a nested comparison is bounded by the total
thickness of the omitted bands. -/
public theorem ThinEnds.width [Fintype Idx] (h : ThinEnds B D α ε) (i : Idx) :
    (1-ε-α i)*B.width i ≤ D.width i ∧ D.width i ≤ B.width i := by
  obtain ⟨f,_,w⟩ := h.window i
  exact w.compare w.positive w.inj w.into w.span
    (fun _ m => w.fill ⟨m.1.le,m.2.le⟩)

public theorem ThinEnds.width_uniform [Fintype Idx] (h : ThinEnds B D α ε) (i : Idx) :
    (1-2*ε)*B.width i ≤ D.width i := by
  apply le_trans _ (h.width i).1
  exact mul_le_mul_of_nonneg_right (by linarith [h.le i]) (B.width_pos i).le

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
