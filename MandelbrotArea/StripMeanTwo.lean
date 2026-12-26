module

public import MandelbrotArea.StripMeanBasic
import Mathlib.Tactic.FunProp

/-!
# Endpoint bounds and positivity of the strip mean slope
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {h H p q : ℝ}

public theorem slope_limit (u : 0 < h)
    (e : ∀ s ∈ Ioo 0 h, ∀ t ∈ Ioo 0 h, (t-s)*q ≤ p*H) : h*q ≤ p*H := by
  have m : Ioo 0 h ⊆ {s : ℝ | (h-s-s)*q ≤ p*H} :=
    fun s j => e s j (h-s) ⟨sub_pos.mpr j.2,sub_lt_self _ j.1⟩
  have c := closure_minimal m (isClosed_le (by fun_prop) continuous_const)
  rw [closure_Ioo u.ne] at c
  have d : (h-0-0)*q ≤ p*H := c (left_mem_Icc.mpr u.le)
  simpa only [sub_zero] using d

public theorem slope_pos (u : 0 < h) (v : 0 < p) {J : ℝ → ℝ}
    (w : ∀ t ∈ Ioo 0 h, 0 < J t)
    (e : ∀ s ∈ Ioo 0 h, ∀ t ∈ Ioo 0 h, J t - J s = (t-s)*q)
    (l : ∀ ε : ℝ, 0 < ε → ∃ s ∈ Ioo 0 h, s < h/2 ∧ J s ≤ p * ε) : 0 < q := by
  have m : h/2 ∈ Ioo 0 h := ⟨half_pos u,half_lt_self u⟩
  have a := w _ m
  obtain ⟨s,i,b,k⟩ := l _ (div_pos (half_pos a) v)
  rw [mul_div_cancel₀ _ v.ne'] at k
  apply pos_of_mul_pos_right _ (sub_pos.mpr b).le
  rw [← e s i _ m]
  exact sub_pos.mpr (k.trans_lt (half_lt_self a))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
