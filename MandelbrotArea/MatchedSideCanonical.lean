module

public import MandelbrotArea.MatchedSideBasic
import Mathlib.Tactic.Linarith

/-!
# A disk lift matching the two canonical sides of a nested end
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {B D : Layout Idx} {α : Idx → ℝ} {ε : ℝ}

public theorem ThinEnds.aligned_canonical [Fintype Idx] (h : ThinEnds B D α ε) (i : Idx) :
    ∃ F, Raises D.proj B.proj disk F ∧ Aligned F ε (B.side i) (D.side i) := by
  obtain ⟨f,d,w⟩ := h.window i
  have u := (B.side i).orient.toEnds
  have v := (D.side i).orient.toEnds
  let F := (D.side i).lift ∘ f ∘ (B.side i).place
  refine ⟨F,⟨v.unchannel_reg.comp (d.analytic.comp u.channel_reg u.to_band)
    (d.into.comp u.to_band),v.to_disk.comp (d.into.comp u.to_band),?_⟩,?_⟩
  · intro z m
    have a := u.to_band m
    exact (v.project D.cover (d.into a)).symm.trans ((d.over _ a).trans
      ((u.project B.cover a).trans (congrArg B.proj (u.inverse.1 m))))
  · intro z m
    have a : (B.side i).place z ∈ band 1 := u.to_band m
    rw [show F z = (D.side i).lift (f ((B.side i).place z)) from rfl,
      (D.side i).placed (d.into a),abs_le]
    have e := (h.pos i).trans_le (h.le i)
    constructor
    · linarith only [w.lower a,mul_le_of_le_one_right e.le a.2.le]
    · exact sub_le_iff_le_add.mpr ((w.upper a).le.trans (add_le_add_left (h.le i) _))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
