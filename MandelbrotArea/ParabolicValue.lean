module

public import MandelbrotArea.SimplePoles
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Variation of a parabolic cycle equation in the parameter

At a cycle of exact period with multiplier one the parameter partial
is the sum of reciprocal derivatives. Were this zero, the associated
simple-pole differential would be invariant.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {q : ℕ} {c p x z : ℂ} {b : ℕ → ℂ}

private lemma step_simple (c b : ℂ) (hx : x ≠ 0) (p : x ≠ z) (m : -x ≠ z) :
    2*z*b / (x-z) + 2*z*b / (-x-z) =
      (2*x)^2 * (b / (quad c x-quad c z) - b/(quad c x-c)) := by
  have s : x^2-z^2 ≠ 0 := sub_ne_zero.mpr fun e ↦ (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim p
    fun t ↦ m (by rw [t,neg_neg])
  have u := sub_ne_zero.mpr p
  have v := sub_ne_zero.mpr m
  unfold quad
  rw [add_sub_add_right_eq_sub,add_sub_cancel_right]
  field_simp
  ring

public lemma Orbit.simple_transfer (h : Orbit c p q) (close : b q = b 0)
    (step : ∀ i < q, b i = 2*point c p i*b (i+1))
    (zero : (∑ i ∈ Finset.range q, b (i+1)) = 0) :
    let Q := simple q (point c p) b
    ∀ x, Esc c x → Q x + Q (-x) = (2*x)^2 * Q (quad c x) := by
  intro Q x hx
  have he : Esc c (quad c x) := by
    obtain ⟨j,hj,l⟩ := ((eventually_ge_atTop (1:ℕ)).and
      ((hx.large h.inside).eventually (eventually_ge_atTop 3))).exists
    refine ⟨j-1,?_⟩
    rwa [← iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel hj]
  have h0 : x ≠ 0 := by
    rintro rfl
    exact not_critical_esc h.inside (by simpa [quad] using he)
  have neg : Esc c (-x) := Esc.back (by simpa [quad] using he)
  let F i := b i / (quad c x-point c p i)
  have eq (i) (hi : i ∈ Finset.range q) :
      b i / (x-point c p i) + b i / (-x-point c p i) =
        (2*x)^2 * (F (i+1) - b (i+1) / (quad c x - c)) := by
    have l := Finset.mem_range.mp hi
    have away {w : ℂ} (hw : Esc c w) : w ≠ point c p i := by
      intro e
      exact avoids h.inside h.pos h.periodic i (e ▸ hw)
    unfold F
    rw [point_step,step i l]
    exact step_simple c _ h0 (away hx) (away neg)
  have rot : (∑ i ∈ Finset.range q, F (i+1)) = ∑ i ∈ Finset.range q, F i := by
    have u := Finset.sum_range_sub F q
    have e : F q = F 0 := by unfold F; rw [close,show point c p q = point c p 0 from h.periodic]
    rw [e,sub_self,Finset.sum_sub_distrib] at u
    exact sub_eq_zero.mp u
  unfold Q simple
  rw [← Finset.sum_add_distrib,Finset.sum_congr rfl eq,
    ← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_div,zero,zero_div,sub_zero,rot]

public theorem Orbit.sum_ne (h : Orbit c p q) (e : mulAt c p q = 1)
    (early : ∀ i, 0 < i → i < q → point c p i ≠ p) :
    (∑ i ∈ Finset.range q, 1 / mulAt c p (i+1)) ≠ 0 := by
  let b i := 1 / mulAt c p i
  intro z
  apply h.no_simple (b:=b) early (by simp [b,mulAt,orbit])
  apply h.simple_transfer _ _ z
  · simp [b,e,show mulAt c p 0 = 1 from rfl]
  · intro i hi
    have t := point_nonzero h.nonzero i hi
    unfold b
    rw [mulAt_step]
    field_simp

public theorem Orbit.first (h : Orbit c p q) (u v : ℂ)
    (j : ℕ) (l : j ≤ q) :
    (tangent c p u v j).1 / mulAt c p j =
      v + (∑ i ∈ Finset.range j, 1 / mulAt c p (i+1))*u := by
  induction j with
  | zero => simp [tangent,mulAt,orbit]
  | succ j ih =>
    have t := earlier_nonzero h.nonzero j (by omega)
    have s := point_nonzero h.nonzero j l
    rw [Finset.sum_range_succ,add_mul,← add_assoc,← ih (by omega),tangent,mulAt_step]
    dsimp only
    field_simp

end NeutralCycle

end
end MandelbrotArea.Periods
