module

public import MandelbrotArea.OrbitPowerBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Nonnegativity on the inner interval
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Visits.OrbitPower
noncomputable section

variable {c : ℂ} {i j k n m h : ℕ} {a b t x y r R X Y A B : ℝ}

/- Positive Bernstein coefficients after changing to the unit interval. -/
public lemma inner_left (p : 1/4 ≤ b) (u : b ≤ 1/2) :
    inner (3/4) b ≤ 1 := by
  let X := 4*b-1
  let Y := 2-4*b
  have w : 0 ≤ X := by unfold X;linarith only [p]
  have z : 0 ≤ Y := by unfold Y;linarith only [u]
  have eq : 1 - inner (3/4) b =
      (14829*Y^10 +
        135712*X*Y^9 +
        516496*X^2*Y^8 +
        1087616*X^3*Y^7 +
        1402400*X^4*Y^6 +
        1142784*X^5*Y^5 +
        577536*X^6*Y^4 +
        165888*X^7*Y^3 +
        20736*X^8*Y^2)/2985984 := by
    unfold inner singleTerm productTerm X Y
    ring
  rw [← sub_nonneg,eq]
  positivity

public lemma inner_right (p : 1/4 ≤ b) (u : b ≤ 1/2) :
    inner (7/9) b ≤ 1 := by
  let X := 4*b-1
  let Y := 2-4*b
  have w : 0 ≤ X := by unfold X;linarith only [p]
  have z : 0 ≤ Y := by unfold Y;linarith only [u]
  have eq : 1 - inner (7/9) b =
      (7293*Y^10 +
        97352*X*Y^9 +
        435364*X^2*Y^8 +
        994944*X^3*Y^7 +
        1340832*X^4*Y^6 +
        1119744*X^5*Y^5 +
        573696*X^6*Y^4 +
        165888*X^7*Y^3 +
        20736*X^8*Y^2)/6718464 := by
    unfold inner singleTerm productTerm X Y
    ring
  rw [← sub_nonneg,eq]
  positivity

public theorem inner_le (p : 1/4 ≤ b) (u : b ≤ 1/2) : inner fraction b ≤ 1 := by
  refine interpolate (fun a ↦ inner a b) ?_ (inner_left p u) (inner_right p u)
  intro a
  unfold inner singleTerm productTerm
  ring

end
end MandelbrotArea.Periods.Renorm.Visits.OrbitPower
