module

public import MandelbrotArea.LocalCubicShare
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
# A first failure in a disk with a moving radius
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y θ : ℝ}
open Rate

/-- A derivative dependent correction on the left is spent only when
the derivative drops. The time correction on the right is spent only
when the gap contains an entire prefix. -/
@[expose] public def Fits (c : ℂ) (m n : ℕ) (R : ℝ) (θ : ℝ := 1) : Prop :=
  (1+32*speed c θ n)*dist (critical n c) c ≤ (1+share m n)*R

public structure Failure (c : ℂ) (m n : ℕ) (R : ℝ) (θ : ℝ := 1) : Prop where
  safe : Safe c n θ
  avoid : Prefix c m R
  pos : 0 < R
  start : 0 < m
  late : m ≤ n
  fits : Fits c m n R θ
  bad : 4096*speed c θ n < share m n^3
  before : ∀ i < n, m ≤ i → Fits c m i R θ → share m i^3 ≤ 4096*speed c θ i

namespace Failure
variable (h : Failure c m n R θ)
include h

public lemma time : 0 < n := h.start.trans_le h.late

public lemma small : 4096*speed c θ n < 1 :=
  h.bad.trans_le (pow_le_one₀ (share_pos h.start h.time).le (share_one h.start h.late))

public lemma distance : dist (critical n c) c ≤ (1+share m n)*R :=
  (le_mul_of_one_le_left dist_nonneg (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) h.safe.speed_pos.le : 0 ≤ 32*speed c θ n))).trans h.fits

public lemma twice : dist (critical n c) c ≤ 2*R := by
  linarith only [h.distance,mul_le_mul_of_nonneg_right (share_one h.start h.late) h.pos.le]

omit h in
public lemma zero (e : 4096*speed c θ k < 8) : 0 < k := by
  rcases k.eq_zero_or_pos with rfl|v
  · norm_num [speed_zero] at e
  exact v

public lemma first_time (v : Near c n n k) : m ≤ k := by
  obtain ⟨a,b,_⟩ := Rate.neighbors h.safe v
  have w : 0 < k := zero (c:=c) (θ:=θ) (by linarith only [h.small,a])
  exact h.avoid.time w (by linarith only [h.pos,b,h.twice])

public lemma strict (v : Near c n n k) : speed c θ n < 2*speed c θ k := by
  obtain ⟨_,_,a⟩ := Rate.neighbors h.safe v
  by_contra! f
  have U := Gap.drift (speed_nonneg h.safe.pos) (speed_nonneg h.safe.pos) (by
    linarith only [h.small] : 16*speed c θ n ≤ 1) f a
  have w := h.first_time v
  have t := share_anti m (h.start.trans_le w) v.1.le
  have H : Fits c m k R θ := U.trans (h.fits.trans
    (mul_le_mul_of_nonneg_right (add_le_add_right t 1) h.pos.le))
  linarith only [h.before k v.1 w H,f,h.bad,(h.safe.weaken v.1.le).speed_pos.le,
    pow_le_pow_left₀ (share_pos h.start h.time).le t 3]

public lemma length (v : Near c n n k) : m ≤ n-k := by
  obtain ⟨j,l,t,p⟩ := Rate.gap h.safe v.1 (Rate.neighbors h.safe v).2.1 (h.strict v).le
  exact (h.avoid.time l (by linarith only [p,h.twice,h.pos])).trans t

end Failure

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
