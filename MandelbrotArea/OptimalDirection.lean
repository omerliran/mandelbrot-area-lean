module

public import MandelbrotArea.OptimalPowers
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# One change of direction in the logarithmic derivative
-/
open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section

namespace Optimal

open Real
variable {x y t b u v s r R : ℝ} {c : ℂ} {n i j m : ℕ}

public lemma ratio_deriv (_p : 0 < b) (l : b < 1) :
    HasDerivAt ratio (ratio b * ((2-b)/(b*(1-b)))) b := by
  have v := hasDerivAt_id' b
  have y := ((v.pow 2).const_mul 2).div (v.const_sub 1) (by simpa using (sub_pos.mpr l).ne')
  apply y.congr_deriv
  simp only [ratio,Pi.pow_apply]
  have := sub_pos.mpr l
  field_simp
  ring

public lemma hurdle_deriv (p : 0 < b) (l : b < 1) :
    HasDerivAt hurdle (hurdle b * (2/(b*(2-b)))) b := by
  have v := hasDerivAt_id' b
  have y := (v.const_mul 3).div (v.const_sub 2) (by dsimp;linarith)
  apply y.congr_deriv
  simp only [hurdle]
  have : 0 < 2-b := by linarith
  field_simp
  ring

public lemma difference_deriv (p : 0 < b) (l : b < 1) :
    HasDerivAt difference (direction b/(b*(2-b))) b := by
  have u := ratio_pos p l
  have v := hurdle_pos p l
  have j := (((ratio_deriv p l).log u.ne').const_mul share).sub
    ((hurdle_deriv p l).log v.ne')
  apply j.congr_deriv
  simp only [mul_div_cancel_left₀ _ u.ne',mul_div_cancel_left₀ _ v.ne',direction]
  have : 0 < 2-b := by linarith
  have := sub_pos.mpr l
  field_simp
  ring

public lemma rise (p : 0 < x) (q : x ≤ y) (l : y < 1) (a : 0 ≤ direction x) :
    difference x ≤ difference y := by
  rcases q.eq_or_lt with e|t
  · rw [e]
  obtain ⟨z,⟨b,d⟩,w⟩ := exists_hasDerivAt_eq_slope difference
    (fun z ↦ direction z / (z*(2-z))) t
    (fun _ h ↦ (difference_deriv (p.trans_le h.1) (h.2.trans_lt l)).continuousAt.continuousWithinAt)
    (fun _ h ↦ difference_deriv (p.trans h.1) (h.2.trans l))
  have k := a.trans (direction_mono p.le b.le (d.trans l))
  apply sub_nonneg.mp
  rw [← zero_mul (y-x),← le_div_iff₀ (sub_pos.mpr t)]
  rw [← w]
  exact div_nonneg k (mul_nonneg (p.trans b).le (by linarith))

public lemma fall (p : 0 < x) (q : x ≤ y) (l : y < 1) (a : direction y ≤ 0) :
    difference y ≤ difference x := by
  rcases q.eq_or_lt with e|t
  · rw [e]
  obtain ⟨z,⟨b,d⟩,w⟩ := exists_hasDerivAt_eq_slope difference
    (fun z ↦ direction z / (z*(2-z))) t
    (fun _ h ↦ (difference_deriv (p.trans_le h.1) (h.2.trans_lt l)).continuousAt.continuousWithinAt)
    (fun _ h ↦ difference_deriv (p.trans h.1) (h.2.trans l))
  have k := (direction_mono (p.trans b).le d.le l).trans a
  apply sub_nonpos.mp
  rw [← zero_mul (y-x),← div_le_iff₀ (sub_pos.mpr t)]
  rw [← w]
  exact div_nonpos_of_nonpos_of_nonneg k (mul_nonneg (p.trans b).le (by linarith))

public lemma no_peak (p : 0 < x) (q : x ≤ y) (l : y ≤ 1/2) :
    difference y ≤ max (difference x) 0 := by
  rcases le_total (direction y) 0 with e|e
  · exact le_max_of_le_left (fall p q (by linarith) e)
  exact le_max_of_le_right ((rise (p.trans_le q) l (by norm_num) e).trans_eq difference_half)

public lemma right_sign (p : 1/2 ≤ x) (l : x < 1) :
    0 ≤ difference x :=
  difference_half.symm.trans_le (rise (by norm_num) p l direction_half.le)

end Optimal

end
end MandelbrotArea.Periods.Renorm.Visits
