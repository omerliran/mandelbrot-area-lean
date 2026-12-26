module

public import MandelbrotArea.OpenCapBasic

/-!
# Pointwise control of the cap straightening in the unit disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {γ : C(I,ℂ)}

/-- The deformation fixes both ends and misses zero at all positive path times. -/
public theorem cap_deform (a : γ 0 = 0) (m : ∀ t, γ t ∈ disk) (k : ∀ t, t ≠ 0 → γ t ≠ 0) :
    (∀ q, capDeform γ q ∈ disk) ∧
      (∀ t, capDeform γ (0,t) = γ t) ∧ (∀ t, capDeform γ (1,t) = (t.val:ℂ)*γ 1) ∧
      (∀ u, capDeform γ (u,0) = 0) ∧ (∀ u, capDeform γ (u,1) = γ 1) ∧
      ∀ q : I × I, q.2 ≠ 0 → capDeform γ q ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u,t⟩
    have l : t.val ≤ (max u t).val := le_max_right u t
    have h := div_le_one_of_le₀ l (unitInterval.nonneg _)
    apply mem_ball_zero_iff.mpr
    rw [capDeform, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (unitInterval.nonneg _) (unitInterval.nonneg _))]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt
      (mem_ball_zero_iff.mp (m _))
  · intro t
    by_cases b : t = 0
    · simp [capDeform, b, a]
    have c := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr b)
    simp [capDeform, div_self c.ne']
  · intro t
    simp [capDeform, max_eq_left unitInterval.le_one']
  · intro u
    simp [capDeform]
  · intro u
    simp [capDeform, max_eq_right unitInterval.le_one']
  · rintro ⟨u,t⟩ b
    have h : 0 < t := unitInterval.pos_iff_ne_zero.mpr b
    have l : 0 < max u t := h.trans_le (le_max_right _ _)
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (div_pos (unitInterval.coe_pos.mpr h) (unitInterval.coe_pos.mpr l)).ne') (k _ l.ne')

end MandelbrotArea.Periods.Renorm.Coverage.Surface
