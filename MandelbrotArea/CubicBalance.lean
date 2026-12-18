module

public import MandelbrotArea.DiskSegment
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
# The cubic comparison of the two earlier visits

For 0 < t ≤ 1/2, put x = 1 − 2t. Expanding the difference in
nonnegative monomials in x and t avoids any numerical estimates.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

public lemma cubic_scale {b : ℝ} (p : 0 < b) (l : b ≤ 1/2) :
    (1-b)^3 * (1+b)^2 * (1-4*b^3+4*b^2) ≤ 1-4*b^3 := by
  let x := 1-2*b
  have u : 0 ≤ x := by unfold x; linarith
  have y : 1-4*b^3 - (1-b)^3 * (1+b)^2 * (1-4*b^3+4*b^2) =
      20*b^8 + 164*b^7*x + 338*b^6*x^2 + 329*b^5*x^3 + 183*b^4*x^4 +
      62*b^3*x^5 + 12*b^2*x^6 + b*x^7 := by unfold x; ring
  rw [← sub_nonneg,y]
  positivity

public lemma cubic_conflict {b : ℝ} (p : 0 < b) (l : b ≤ 1/2)
    (w : 0 ≤ R) (a : r < 4 * (R+r) * b^3)
    (h : b*R < (1+b)^2 * (r+b*R) * (1-b)^3) : False := by
  have k : 0 < 1-4*b^3 := by
    linarith only [pow_le_pow_left₀ p.le l 3]
  have u : (1-4*b^3) * (r+b*R) ≤ b*R*(1-4*b^3+4*b^2) := by linarith only [a]
  have y := mul_le_mul_of_nonneg_left u (show 0 ≤ (1-b)^3*(1+b)^2 by
    have : 0 < 1-b := by linarith
    positivity)
  linarith only [mul_lt_mul_of_pos_left h k,y,
    mul_le_mul_of_nonneg_left (cubic_scale p l) (mul_nonneg p.le w)]

public lemma earlier_strict {T X Y B : ℝ} (q : 0 ≤ B) (t : 0 < T) (v : 0 ≤ X)
    (a : 1 ≤ X^3 * Y) (h : T^3 * B < 1)
    (u : 0 < R) (l : R * Y ≤ A * B) :
    R < A * (X/T)^3 := by
  have e : 0 < Y := pos_of_mul_pos_right (one_pos.trans_le a) (by positivity)
  have w : 0 < A*B := (mul_pos u e).trans_le l
  have d : 0 < X := lt_of_le_of_ne v fun r ↦ by rw [← r] at a; norm_num at a
  have f : 0 < A := pos_of_mul_pos_left w q
  rw [div_pow,← mul_div_assoc,lt_div_iff₀ (pow_pos t 3)]
  linarith only [mul_le_mul_of_nonneg_left l (show 0 ≤ X^3*T^3 by positivity),
      mul_le_mul_of_nonneg_left a (show 0 ≤ R*T^3 by positivity),
      mul_lt_mul_of_pos_left h (show 0 < A*X^3 by positivity)]

end
end MandelbrotArea.Periods.Renorm.Visits
