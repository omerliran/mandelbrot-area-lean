module

public import MandelbrotArea.MatchedSideBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A single point testing both ranks of a long passage
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx}

public theorem Passage.probe (E : Passage S) (w : 1000000*E.near ≤ E.far) :
    ∃ z ∈ disk, E.start.rank z = 0 ∧ |E.finish.rank z| < 1/400 := by
  let W : ℂ := ⟨0,1000*E.near⟩
  have p := E.data.near_pos
  have u : 0 < W.im := mul_pos (by norm_num : (0:ℝ) < 1000) p
  have m := E.data.first.in_disk u
  have e := E.data.first.back u.le
  refine ⟨_,m,?_,?_⟩
  · rw [Side.rank,rankAt,e]
    exact zero_div _
  have v := mul_pos (sub_pos.mpr E.data.far) u
  have l := mul_le_mul_of_nonneg_right w p.le
  rw [Side.rank,abs_lt]
  constructor
  all_goals
    rw [← mul_lt_mul_iff_right₀ v,E.data.rank m e,Complex.sq_norm,Complex.normSq_apply]
    simp only [W]
    linarith only [l,sq_pos_of_pos p]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
