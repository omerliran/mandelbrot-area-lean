module

public import MandelbrotArea.LocalCubicTargetSelect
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
# Many visits at a radius proportional to the derivative
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Target
variable {w : ℕ → ℝ}

public lemma large_count {H : ℕ} (q₀ : 0 < q) (p : 0 < N)
    (d : 128*(q:ℝ)^2*(q*(64*B)^2+1) < N)
    (t : 1 ≤ (q:ℝ)*X)
    (e : X^3*(N:ℝ)^4 ≤ 16384*((H:ℝ)+1)^2) :
    (q:ℝ)*(N*(64*B)^2) < H := by
  have a : (1:ℝ) ≤ q := by exact_mod_cast q₀
  have v : (1:ℝ) ≤ N := by exact_mod_cast p
  have k := pow_le_pow_left₀ zero_le_one t 3
  rw [mul_pow,one_pow] at k
  have h : (N:ℝ)^2 ≤ 128*(q:ℝ)^2*((H:ℝ)+1) := by
    apply le_of_sq_le_sq _ (by positivity)
    have z := mul_le_mul_of_nonneg_right a (show 0 ≤ (q:ℝ)^3*((H:ℝ)+1)^2 by positivity)
    linarith only [z,mul_le_mul_of_nonneg_right k (show 0 ≤ (N:ℝ)^4 by positivity),
      mul_le_mul_of_nonneg_left e (show 0 ≤ (q:ℝ)^3 by positivity)]
  by_contra! u
  have z := mul_le_mul_of_nonneg_left (show (H:ℝ)+1 ≤ (N:ℝ)*(q*(64*B)^2+1) by
    linarith only [v,u]) (show 0 ≤ 128*(q:ℝ)^2 by positivity)
  linarith only [z,h,mul_lt_mul_of_pos_left d (show 0 < (N:ℝ) by positivity)]

public lemma count_bound (s : NoShort c (i+1)) (v : Start c (critical i c) m A)
    (p : 0 < A) (u : A ≤ ‖critical i c‖) (w : 0 < m) (d : 0 < r)
    (t : ‖critical i c‖ ≤ 2*r) (z : A = (N:ℝ)^4*r^2*‖dyn c i‖) :
    share m (i+1)^3*(N:ℝ)^4 ≤
      16384*((hits c (critical i c) i A).card+1:ℝ)^2 := by
  let H := hits c (critical i c) i A
  have g := localized s v p u w
  rw [Rescaling.critical_step] at g
  have a := pow_le_pow_left₀ (norm_nonneg _) t 2
  have b := mul_le_mul_of_nonneg_right a (show 0 ≤ ‖dyn c i‖*((H.card:ℝ)+1)^2 by positivity)
  change share m (i+1)^3*A ≤ 2048*‖critical i c‖*(2*‖critical i c‖*‖dyn c i‖) *
    ((H.card:ℝ)+1)^2 at g
  change _ ≤ 16384*((H.card:ℝ)+1)^2
  rw [z] at g
  apply le_of_mul_le_mul_right _ (mul_pos (sq_pos_of_pos d) (norm_pos_iff.mpr
    (s.weaken (Nat.le_succ i)).nonzero))
  linarith only [g,b]

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
