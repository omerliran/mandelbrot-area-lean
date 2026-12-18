module

public import MandelbrotArea.SegmentCoverage
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An exact relation for the velocity of two preimages
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace GapVelocity

variable {j n m : ℕ} {z' : ℂ}

/-- Half the logarithmic derivative of the absolute inverse derivative. -/
@[expose] public def S (q i : ℕ) (t : ℝ) := -rate q i t / 2

@[expose] public def U (q i : ℕ) (t : ℝ) := v q i t / mark q i t

/-- A normalized derivative of squared separation. -/
@[expose] public def gap (q i n j : ℕ) (t : ℝ) :=
  (mark q i t - mark n j t)^2 * (S q i t + S n j t) -
    (mark q i t - mark n j t) * (v q i t - v n j t)

public lemma back (q i : ℕ) (t : ℝ) :
    S q i t = S q (i+1) t + U q (i+1) t / 2 := by
  rw [S,S,U,rate_step];ring

public lemma product_v (h : Shadow t q z) (b : i < q-1) :
    v q (i+1) t = mark q (i+1) t * U q (i+1) t :=
  (mul_div_cancel₀ _ (mark_ne h b)).symm

private lemma algebra (x y u w s r t : ℝ) :
    4*(x^2+y^2)*((x-y)^2*(s+r)-(x-y)*(x*u-y*w)) =
    2*((x^2+t-(y^2+t))^2*(s+u/2+(r+w/2))-
       (x^2+t-(y^2+t))*(2*x*(x*u)+1-(2*y*(y*w)+1))) +
    (x-y)^4*((2*s-u)+(2*r-w)) := by ring

public theorem recurrence (h : Shadow t q z) (p : Shadow t n z')
    (b : i < q-1) (d : j < n-1) :
    4*(mark q (i+1) t^2 + mark n (j+1) t^2)*gap q (i+1) n (j+1) t =
      2*gap q i n j t +
      (mark q (i+1) t - mark n (j+1) t)^4 *
        ((2*S q (i+1) t - U q (i+1) t) +
        (2*S n (j+1) t - U n (j+1) t)) := by
  rw [gap,gap,mark_step h b,mark_step p d,v_step h b,v_step p d,
    back q i,back n j,product_v h b,product_v p d]
  exact algebra _ _ _ _ _ _ _

public lemma symmetry (q i n j : ℕ) (t : ℝ) : gap q i n j t = gap n j q i t := by
  rw [gap,gap];ring

public lemma against_zero (h : Shadow t q z) (b : i < q) (n : ℕ) :
    gap q i n 0 t = mark q i t^2 * (S q i t - U q i t) := by
  simp only [gap,mark,S,v_zero,rate_zero]
  rcases i with _|i
  · simp [mark]
  rw [product_v h (i:=i) (by omega)];ring

/-- The one-point comparison along the first i inverse steps. -/
@[expose] public def Bound (q i : ℕ) (t : ℝ) :=
  ∀ k ≤ i, U q k t ≤ S q k t

public lemma Bound.earlier (b : Bound q i t) (l : j ≤ i) : Bound q j t :=
  fun k e ↦ b k (e.trans l)

public theorem Bound.nonnegative (b : Bound q i t) : 0 ≤ S q i t := by
  induction i with
  | zero => simp [S]
  | succ i ih =>
    have e := ih (b.earlier (Nat.le_succ i))
    rw [back] at e
    linarith only [e,b (i+1) le_rfl]

public theorem Bound.pair (b : Bound q i t) (d : Bound n j t)
    (h : Shadow t q z) (p : Shadow t n z') (l : i < q) (m : j < n) :
    0 ≤ gap q i n j t := by
  induction i generalizing j with
  | zero =>
    rw [symmetry,against_zero p m]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (d j le_rfl))
  | succ i ih =>
    rcases j with _|j
    · rw [against_zero h l]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (b _ le_rfl))
    have a := ih (b.earlier (Nat.le_succ i)) (d.earlier (Nat.le_succ j))
      (by omega) (by omega)
    have u : 0 < mark q (i+1) t^2 := sq_pos_of_ne_zero (mark_ne h (by omega))
    apply nonneg_of_mul_nonneg_right _ (show 0 <
      4*(mark q (i+1) t^2 + mark n (j+1) t^2) by positivity)
    rw [recurrence h p (by omega) (by omega)]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (by linarith only [b.nonnegative,d.nonnegative,b _ le_rfl,d _ le_rfl]))

public theorem bound_iff (h : Shadow t q z) (l : i < q) :
    Bound q i t ↔ ∀ k ≤ i, ∀ j ≤ i, 0 ≤ gap q k q j t := by
  refine ⟨fun b k e j f ↦ (b.earlier e).pair (b.earlier f) h h
    (e.trans_lt l) (f.trans_lt l),fun u k e ↦ ?_⟩
  rcases k with _|k
  · simp [U,S]
  have r := u _ e 0 (Nat.zero_le _)
  rw [against_zero h (e.trans_lt l)] at r
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right r (sq_pos_of_ne_zero (mark_ne h (by omega))))

end GapVelocity

end
end MandelbrotArea.Rigidity.Segment
