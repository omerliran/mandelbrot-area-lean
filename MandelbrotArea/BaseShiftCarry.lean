module

public import MandelbrotArea.BaseShiftBasic

/-!
# Deck translations of passages and their logarithmic endpoints
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {g : ℂ → ℂ} {z : ℂ}

public theorem Passage.carry (E : Passage S) (d : ClosedDeck S.proj g) :
    ∃ F : Passage S, F.start = E.start.move d ∧ F.finish = E.finish.move d := by
  apply (E.start.move d).join (E.finish.move d)
  intro e
  exact E.different ((d.closed.injOn.image_eq_image_iff E.start.bound E.finish.bound).mp e)

public theorem Passage.slide (d : ClosedDeck S.proj g)
    (a : g '' E.start.arc = F.start.arc) (b : g '' E.finish.arc = F.finish.arc)
    (h : z ∈ disk) :
    F.start.place (g z) = E.start.place z + ((F.lo - E.lo : ℝ):ℂ) := by
  have start : E.start.move d = F.start := Side.arc_ext a
  have finish : E.finish.move d = F.finish := Side.arc_ext b
  have f := F.data
  rw [← start, ← finish] at f
  obtain ⟨k, _, p, moved, _, scale⟩ := E.data.translate d
  obtain ⟨near, _, _⟩ := moved.unique f
  have shift : F.lo - E.lo = stride k := by
    rw [lo, lo, ← near, abscissa, abscissa, Real.log_mul p.ne' E.data.near_pos.ne',
      add_div, add_sub_cancel_right, stride]
  have nz : target E.start.left E.start.right z ≠ 0 :=
    fun e => (E.start.orient.up h).ne' (by rw [e, Complex.zero_im])
  rw [shift, ← start]
  change level (target (g E.start.left) (g E.start.right) (g z)) =
    level (target E.start.left E.start.right z) + (stride k : ℂ)
  rw [scale z h, level_scale p nz]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
