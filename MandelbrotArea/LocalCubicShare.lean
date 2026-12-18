module

public import MandelbrotArea.LocalCubicNeighbor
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

/-!
# Relative time and the amount of room reserved for earlier visits
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

@[expose] public def share (m n : ℕ) := (m:ℝ)/n

public lemma share_pos (v : 0 < m) (w : 0 < n) : 0 < share m n := by
  unfold share;positivity

public lemma share_one (v : 0 < m) (w : m ≤ n) : share m n ≤ 1 := by
  have p := v.trans_le w
  unfold share
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast w)

public lemma share_mono (m : ℕ) (w : k ≤ n) : share k m ≤ share n m :=
  div_le_div_of_nonneg_right (by exact_mod_cast w) (by positivity)

public lemma share_anti (m : ℕ) (v : 0 < k) (w : k ≤ n) : share m n ≤ share m k :=
  div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast w)

public lemma share_mul (m n : ℕ) (p : 0 < k) :
    share m k * share k n = share m n := by
  unfold share
  exact div_mul_div_cancel₀ (by positivity)

public lemma share_sub (l : k < n) :
    share k n = 1-share (n-k) n := by
  have e := Nat.zero_lt_of_lt l
  unfold share
  rw [Nat.cast_sub l.le]
  field_simp
  ring

public lemma room (p : 0 < m) (l : 0 < k) (v : m ≤ k) (w : m ≤ n-k) :
    share m n + share m n ^ 3 ≤ share m k := by
  have e : k < n := by omega
  have t := share_pos p (l.trans e)
  have u := share_one p (v.trans e.le)
  have y := share_mul m n l
  rw [share_sub e] at y
  have a := mul_le_mul_of_nonneg_left (share_mono n w) (share_pos p l).le
  have h : share m n^3 ≤ share m n^2 :=
    pow_le_pow_of_le_one t.le u (by decide)
  linarith only [h,y,a,mul_le_mul_of_nonneg_right (share_anti m l e.le) t.le]

public lemma compare (u : 0 < k) (t : 0 < n)
    (p : share m k^3 ≤ 4096*D) (h : 4096*E < share m n^3) :
    E < share k n^3 * D := by
  have g := mul_le_mul_of_nonneg_left p (pow_nonneg (share_pos u t).le 3)
  rw [← mul_pow,mul_comm (share k n),share_mul _ _ u] at g
  linarith only [h,g]

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
