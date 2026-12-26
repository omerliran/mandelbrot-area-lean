module

public import MandelbrotArea.OppositeSpanBasic
import Mathlib.Tactic.Ring

/-!
# The real interval carried to the positive axis
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {p q k t : ℝ}

public theorem across_positive (s₀ : 0 < k) (i : p < q) (j : t ≠ p) :
    (∃ x : ℝ, 0 < x ∧ across p q k (-(t:ℂ)) = x) ↔ t ∈ Ioo p q := by
  have e : across p q k (-(t:ℂ)) = ((k * ((q-t)/(t-p)) : ℝ) : ℂ) := by
    rw [across, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_sub, show -(t:ℂ) + q = q - (t:ℂ) by ring,
      show -(t:ℂ) + p = -((t:ℂ) - p) by ring, div_neg, neg_mul_neg]
  rw [e]
  constructor
  · rintro ⟨x, hx, eq⟩
    rw [← Complex.ofReal_injective eq] at hx
    have r := pos_of_mul_pos_right hx s₀.le
    rcases lt_or_gt_of_ne j with l | l
    · exact ((div_neg_of_pos_of_neg (sub_pos.mpr (l.trans i)) (sub_neg.mpr l)).not_ge r.le).elim
    · have u := (lt_div_iff₀ (sub_pos.mpr l)).mp r
      rw [zero_mul] at u
      exact ⟨l, sub_pos.mp u⟩
  · rintro ⟨l, u⟩
    exact ⟨_, mul_pos s₀ (div_pos (sub_pos.mpr u) (sub_pos.mpr l)), rfl⟩

public theorem across_zero (s₀ : 0 < p) (q k : ℝ) :
    across p q k 0 = -((k*q/p:ℝ):ℂ) := by
  have ne := Complex.ofReal_ne_zero.mpr s₀.ne'
  rw [across, zero_add, zero_add, Complex.ofReal_div, Complex.ofReal_mul, neg_mul, neg_inj]
  apply (eq_div_iff ne).mpr
  rw [mul_assoc, div_mul_cancel₀ _ ne]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
