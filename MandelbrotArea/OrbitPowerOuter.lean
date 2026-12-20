module

public import MandelbrotArea.OrbitPowerBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Nonnegativity on the outer interval
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Visits.OrbitPower
noncomputable section

variable {c : ℂ} {i j k n m h : ℕ} {a b t x y r R X Y A B : ℝ}

/- Positive Bernstein coefficients after changing to the unit interval. -/
public lemma outer_left (p : 0 ≤ b) (u : b ≤ 1/4) :
    outer (3/4) b ≤ 1 := by
  let X := 4*b
  let Y := 1-4*b
  have w : 0 ≤ X := by unfold X;linarith only [p]
  have z : 0 ≤ Y := by unfold Y;linarith only [u]
  have eq : 1 - outer (3/4) b =
      (297728*X*Y^9 +
        2221312*X^2*Y^8 +
        7249568*X^3*Y^7 +
        13566992*X^4*Y^6 +
        16007851*X^5*Y^5 +
        12301319*X^6*Y^4 +
        6115598*X^7*Y^3 +
        1874578*X^8*Y^2 +
        314363*X^9*Y +
        20904*X^10)/2985984 := by
    unfold outer singleTerm productTerm X Y
    ring
  rw [← sub_nonneg,eq]
  positivity

public lemma outer_right (p : 0 ≤ b) (u : b ≤ 1/4) :
    outer (7/9) b ≤ 1 := by
  let X := 4*b
  let Y := 1-4*b
  have w : 0 ≤ X := by unfold X;linarith only [p]
  have z : 0 ≤ Y := by unfold Y;linarith only [u]
  have eq : 1 - outer (7/9) b =
      (782080*X*Y^9 +
        5953408*X^2*Y^8 +
        19919392*X^3*Y^7 +
        38457052*X^4*Y^6 +
        47206615*X^5*Y^5 +
        38183215*X^6*Y^4 +
        20324134*X^7*Y^3 +
        6849394*X^8*Y^2 +
        1321423*X^9*Y +
        110568*X^10)/6718464 := by
    unfold outer singleTerm productTerm X Y
    ring
  rw [← sub_nonneg,eq]
  positivity

public theorem outer_le (p : 0 ≤ b) (u : b ≤ 1/4) : outer fraction b ≤ 1 := by
  refine interpolate (fun a ↦ outer a b) ?_ (outer_left p u) (outer_right p u)
  intro a
  unfold outer singleTerm productTerm
  ring

end
end MandelbrotArea.Periods.Renorm.Visits.OrbitPower
