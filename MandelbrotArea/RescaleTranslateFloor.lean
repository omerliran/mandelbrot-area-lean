module

public import MandelbrotArea.RescaleAlong
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax

/-!
# A lower bound after translating the terminal value
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Contraction.Carve
variable {η ι σ α β γ D H M : ℝ}

/-- The product estimate at a one-step record also controls a
translated function. The reference value can be arbitrarily large. -/
public lemma translate_arith {P X Y W : ℝ}
    (p : 0 < P) (x : 0 ≤ X) (w : 0 ≤ W)
    (t : 0 < b) (k : 1 ≤ K) (a : 1 ≤ A)
    (o : 0 < β) (j : β ≤ 1) (u : β*b ≤ P) (v : Y ≤ P + W)
    (s : 0 < σ) (r : σ * P * b ≤ 64*A*X*(Y+8*K*X))
    (l : 1 ≤ T) (g : 64*A*(1+8*K) ≤ σ*β*T) :
    b^2 ≤ T*X*(b+W) := by
  have e := zero_le_one.trans a
  have m := zero_le_one.trans k
  rcases le_total b X with q|q
  · have h := q.trans (le_mul_of_one_le_left x l)
    rw [sq]
    exact mul_le_mul h (le_add_of_nonneg_right w) t.le (t.le.trans h)
  have f : β*b*(Y+8*K*X) ≤ (1+8*K)*P*(b+W) := by
    have h := mul_le_mul_of_nonneg_left v (mul_pos o t).le
    have i := mul_le_mul_of_nonneg_left (mul_le_mul u q x p.le)
      (show 0 ≤ 8*K by positivity)
    linarith only [h,i,mul_le_mul_of_nonneg_right j (mul_pos t p).le,
      mul_le_mul_of_nonneg_right u w,mul_nonneg (mul_nonneg m p.le) w]
  apply le_of_mul_le_mul_left _ (show 0 < σ*β*P by positivity)
  linarith only [mul_le_mul_of_nonneg_right r (mul_pos o t).le,
    mul_le_mul_of_nonneg_left f (show 0 ≤ 64*A*X by positivity),
    mul_le_mul_of_nonneg_right g (show 0 ≤ P*X*(b+W) by positivity)]

@[expose] public def deviation (c : ℂ) (n : ℕ) := fun z ↦ (quad c)^[n] z - critical n c

public lemma regular (c : ℂ) (n : ℕ) : AnalyticOnNhd ℂ (deviation c n) univ :=
  (iterate_entire c n).sub analyticOnNhd_const

public lemma slope_eq (c : ℂ) (n : ℕ) (z : ℂ) :
    deriv (deviation c n) z = deriv ((quad c)^[n]) z :=
  ((iterate_entire c n z (mem_univ _)).differentiableAt.hasDerivAt.sub_const _).deriv

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
