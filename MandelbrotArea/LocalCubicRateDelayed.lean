module

public import MandelbrotArea.LocalCubicRateClearance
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
# A period-independent derivative floor off the deep cores of attracting components
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Rate
variable {θ : ℝ} {g : ℂ → ℂ}

public lemma Delayed.lower (j : Delayed x n q) (u : 0 < q) (s : Safe x (n+1) θ) :
    1 ≤ 4096*(q:ℝ)^3*speed x θ (n+1) := by
  have e := returns (m:=n/q+1) s (Nat.succ_pos _) (fun i t ↦ j i (Nat.lt_succ_of_le
    ((Nat.mul_le_mul_left _ (Nat.le_of_lt_succ t)).trans (Nat.mul_div_le _ _))))
  have f : 1 ≤ (q:ℝ)*(((n/q+1:ℕ):ℝ)/(n+1)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.lt_mul_div_succ n u
  have g := one_le_pow₀ f (n:=3)
  rw [mul_pow] at g
  linarith only [g,mul_le_mul_of_nonneg_left e (show 0 ≤ (q:ℝ)^3 by positivity)]

public theorem Away.lower (w : Away x (n+1) B) (b : 512 ≤ B)
    (u : 0 < q) (j : Delayed x n q) :
    1 ≤ 4096*(q:ℝ)^3*B^(16*q)*‖dyn x (n+1)‖ := by
  obtain ⟨θ,t,h,v⟩ := choose (show 1 ≤ B by linarith only [b]) q n
  have a := w.safe b u j t h v
  rw [← speed_mul a]
  have l := j.lower u a
  calc
    _ ≤ _ := l
    _ = 4096*(q:ℝ)^3*speed x θ (n+1)*(B^(16*q)*θ^(n+1)) := by rw [v,mul_one]
    _ = _ := by ring

public theorem delayed (s : c ∉ attracting) (h : Schottky.clear x d (n+1))
    (p : 0 < d) {L : ℝ} (l : 1 ≤ L) (v : dist c x ≤ L*d)
    (u : 0 < q) (j : Delayed x n q) :
    1 ≤ 4096*(q:ℝ)^3*(512*(L+1))^(16*q)*‖dyn x (n+1)‖ :=
  (away s h p l v).lower (by linarith only [l]) u j

end Rate

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
