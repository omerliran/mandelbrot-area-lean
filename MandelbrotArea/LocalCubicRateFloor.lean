module

public import MandelbrotArea.LocalCubicRateParameter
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
# Local return times replace the absolute period in the parameter derivative bound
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

public theorem floor (s : c ∉ attracting) (h : Schottky.clear c d N)
    (l : dist c x < d) (t : n+1 ≤ N)
    (p : 0 ≤ A) (r : 10^24*d*(n+1:ℕ) ≤ A*N*(d-dist c x))
    (u : 0 < m) (w : ∀ i : ℕ, i+1 < m → 16*‖critical n x‖ ≤ ‖critical i x‖) :
    ((m:ℝ)/(n+1))^3 ≤ 4096*Real.exp A*‖dyn x (n+1)‖ := by
  have y : 0 < ((n+1:ℕ):ℝ) := by positivity
  have g : 10^24*d ≤ (A/((n+1:ℕ):ℝ))*(N*(d-dist c x)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ y,← mul_assoc A]
    exact r
  have b := parameter s h l (div_nonneg p y.le) g
  have e := returns (b.weaken t) u w
  rw [speed,← Real.exp_nat_mul,mul_neg,mul_div_cancel₀ _ y.ne',Real.exp_neg,
    div_inv_eq_mul] at e
  linarith only [e]

public lemma fraction (s : c ∉ attracting) (h : Schottky.clear c d N)
    (l : dist c x < d) (t : n+1 ≤ N)
    (p : 0 ≤ A) (r : 10^24*d*(n+1:ℕ) ≤ A*N*(d-dist c x))
    (j : 1 ≤ B) (w : ∀ i : ℕ, B*(i+1:ℕ) < (n+1:ℕ) →
      16*‖critical n x‖ ≤ ‖critical i x‖) :
    1 ≤ 4096*B^3*Real.exp A*‖dyn x (n+1)‖ := by
  classical
  have b : x ∈ ball c d := mem_ball.mpr (by rwa [dist_comm])
  have e : ∃ i : ℕ, ‖critical i x‖ < 16*‖critical n x‖ :=
    ⟨n,by linarith only [norm_pos_iff.mpr (h x b n t)]⟩
  let i := Nat.find e
  have a := floor (m:=i+1) s h l t p r (Nat.succ_pos _)
    (fun k v ↦ le_of_not_gt (Nat.find_min e (show k < i by omega)))
  have f : 1 ≤ B*(((i+1:ℕ):ℝ)/(n+1)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    have g : ((n+1:ℕ):ℝ) ≤ B*(i+1:ℕ) := le_of_not_gt fun y ↦
      (Nat.find_spec e).not_ge (w i y)
    simpa only [Nat.cast_add,Nat.cast_one] using g
  have g := one_le_pow₀ f (n:=3)
  rw [mul_pow] at g
  linarith only [g,mul_le_mul_of_nonneg_left a (pow_nonneg (zero_le_one.trans j) 3)]

end Rate

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
