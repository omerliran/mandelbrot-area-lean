module

public import MandelbrotArea.AnnulusTurnRing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Interpolating two logarithmic loops in the punctured disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

/-- Straight interpolation in the left half-plane keeps both the puncture
and the unit circle out of the homotopy after exponentiation. -/
public theorem between_turns {A B : I → ℂ} (a : Continuous A) (b : Continuous B)
    (p : ∀ u, (A u).re < 0) (q : ∀ u, (B u).re < 0)
    (c : A 1 = A 0) (d : B 1 = B 0) :
    ∃ H : I × I → ℂ, Continuous H ∧ (∀ w, H w ∈ disk ∧ H w ≠ 0) ∧
      (∀ u, H (0,u) = wind (u:ℝ) * Complex.exp (A u)) ∧
      (∀ u, H (1,u) = wind (u:ℝ) * Complex.exp (B u)) ∧
      (∀ t, H (t,1) = H (t,0)) := by
  let E : I × I → ℂ := fun w =>
    ((1 - (w.1 : ℝ) : ℝ) : ℂ) * A w.2 + ((w.1 : ℝ) : ℂ) * B w.2
  have he : Continuous E := by unfold E; fun_prop
  refine ⟨fun w => wind (w.2 : ℝ) * Complex.exp (E w),
    (turn_cont.comp continuous_snd).mul he.cexp, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t,u⟩
    constructor
    · apply mem_ball_zero_iff.mpr
      rw [norm_mul, turn_wind, one_mul, Complex.norm_exp, Real.exp_lt_one_iff]
      simp only [E, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      let m := max (A u).re (B u).re
      calc
        _ ≤ (1 - (t : ℝ)) * m + (t : ℝ) * m :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr t.2.2))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) t.2.1)
        _ = m := by ring
        _ < 0 := max_lt (p u) (q u)
    · apply mul_ne_zero _ (Complex.exp_ne_zero _)
      exact norm_ne_zero_iff.mp ((turn_wind u).trans_ne one_ne_zero)
  · intro u
    simp [E]
  · intro u
    simp [E]
  · intro t
    simp only [E, turn_closed, c, d]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
