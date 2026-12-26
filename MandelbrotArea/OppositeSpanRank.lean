module

public import MandelbrotArea.OppositeSpanBasic
public import MandelbrotArea.OppositeSpanExist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing the ranks of opposite intervals in one coordinate
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {L₀ R₀ L₁ R₁ z w : ℂ} {p q k : ℝ}

public theorem Opposite.rank (h : Opposite L₀ R₀ L₁ R₁ p q k)
    (i : z ∈ disk) (e : target L₀ R₀ z = w) :
    (q-p) * w.im * rankAt L₁ R₁ z = -(‖w‖^2 + (p+q)*w.re + p*q) := by
  rw [rankAt,← mul_div_assoc,div_eq_iff (h.second.up i).ne',
    h.transition (h.first.ne_right i) (h.second.ne_right i),e,across_re,across_im]
  ring

public theorem Opposite.lead (h : Opposite L₀ R₀ L₁ R₁ p q k)
    (i : z ∈ disk) (e : target L₀ R₀ z = w) :
    rankAt L₁ R₁ z < rankAt L₀ R₀ z ↔ 0 < ‖w‖^2 + 2*q*w.re + p*q := by
  have j : 0 < w.im := e ▸ h.first.up i
  have m := mul_pos (sub_pos.mpr h.far) j
  rw [← mul_lt_mul_iff_right₀ m,h.rank i e,rankAt,e,mul_assoc,mul_div_cancel₀ _ j.ne']
  constructor <;> intro a <;> linarith only [a]

public theorem Opposite.lower (h : Opposite L₀ R₀ L₁ R₁ p q k)
    (i : z ∈ disk) (e : 0 ≤ rankAt L₀ R₀ z) :
    rankAt L₁ R₁ z < 0 := by
  have j := h.first.up i
  have m := mul_pos (sub_pos.mpr h.far) j
  rw [rankAt,le_div_iff₀ j,zero_mul] at e
  rw [← mul_lt_mul_iff_right₀ m,mul_zero,h.rank i rfl,neg_lt_zero]
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (sq_nonneg _) (mul_nonneg (add_pos h.near_pos h.far_pos).le e))
    (mul_pos h.near_pos h.far_pos)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
