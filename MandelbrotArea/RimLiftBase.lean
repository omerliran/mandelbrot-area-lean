module

public import MandelbrotArea.RimLiftBasic
import Mathlib.Tactic.Linarith

/-!
# The terminal half-band lies over the base of the passage
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {z : ℂ} {v : I → ℂ}

public theorem Passage.near_finish (E : Passage S) (p : z ∈ E.finish.lowBand (1/2)) :
    (E.start.place z).re ∈ E.base := by
  have low : channel E.finish.left E.finish.right z ∈ band (1/2) :=
    ⟨(E.finish.orient.to_band p.1).1,p.2⟩
  have pos := E.finish.orient.low_pos low
  rw [E.finish.orient.inverse.1 p.1] at pos
  let w := E.start.coord z
  have up : 0 < w.im := E.data.first.up p.1
  have rank := mul_pos (mul_pos (sub_pos.mpr E.data.far) up) pos
  rw [E.data.rank p.1 (show target E.start.left E.start.right z = w from rfl)] at rank
  have bound := mul_le_mul_of_nonneg_left (abs_le.mp (Complex.abs_re_le_norm w)).1
    (add_pos E.data.near_pos E.data.far_pos).le
  have neg : (‖w‖-E.near)*(‖w‖-E.far) < 0 := by linarith only [rank,bound]
  have e : w = unfoldLevel (E.start.place z) := by
    have t := E.start.lifted (show E.start.place z ∈ band 1 from E.start.orient.to_band p.1)
    rwa [show E.start.lift (E.start.place z) = z from E.start.orient.inverse.1 p.1] at t
  apply (base_iff E.data.near_pos E.data.far_pos).mpr
  rw [← unfold_norm,← e]
  rcases mul_neg_iff.mp neg with h | h
  · exact ⟨sub_pos.mp h.1,sub_neg.mp h.2⟩
  exact (E.data.far.not_ge ((sub_pos.mp h.2).trans (sub_neg.mp h.1)).le).elim

public theorem Passage.tail_base (E : Passage S) (p : LowFinish E.finish v) :
    ∀ᶠ t in 𝓝[<] (1:I), (E.start.place (v t)).re ∈ E.base := by
  obtain ⟨_,a,b⟩ := p (1/2) (half_pos zero_lt_one)
  filter_upwards [Ioo_mem_nhdsLT a] with t m
  exact E.near_finish (b m)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
