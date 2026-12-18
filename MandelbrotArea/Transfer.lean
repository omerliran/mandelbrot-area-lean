module

public import MandelbrotArea.CyclePoles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Cyclic transfer of simple-pole coefficients

A single finite sum is the coefficient left at the critical value.
It cannot vanish by the exterior area estimate.
-/

open Metric Filter Set Function
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

private lemma pole_step {x z : ℂ} (c b : ℂ) (hx : x ≠ 0) (hz : z ≠ 0)
    (p : x ≠ z) (m : -x ≠ z) :
    pole z (2*z*b+1/z) x + pole z (2*z*b+1/z) (-x) =
      (2*x)^2 * (pole (quad c z) b (quad c x) - b/(quad c x-c)) := by
  have s : x^2-z^2 ≠ 0 := sub_ne_zero.mpr fun e ↦ (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim p
    fun t ↦ m (by rw [t,neg_neg])
  have u := sub_ne_zero.mpr p
  have v := sub_ne_zero.mpr m
  unfold pole quad
  rw [add_sub_add_right_eq_sub,add_sub_cancel_right]
  field_simp
  ring

variable {c p : ℂ} {q : ℕ}

@[expose] public def point (c p : ℂ) (i : ℕ) := (quad c)^[i] p
@[expose] public def mulAt (c p : ℂ) (i : ℕ) := (orbit c p i).2

public lemma point_step (c p : ℂ) (i : ℕ) :
    point c p (i+1) = quad c (point c p i) := iterate_succ_apply' _ _ _

public lemma mulAt_step (c p : ℂ) (i : ℕ) :
    mulAt c p (i+1) = 2*point c p i*mulAt c p i := by
  simp only [mulAt,orbit,(state _ _ _).1,point]

public lemma earlier_nonzero (ne : mulAt c p q ≠ 0) (i : ℕ) (hi : i ≤ q) : mulAt c p i ≠ 0 := by
  intro e
  apply ne
  clear ne
  induction q,hi using Nat.le_induction with
  | base => exact e
  | succ j _ ih => rw [mulAt_step,ih,mul_zero]

public lemma point_nonzero (ne : mulAt c p q ≠ 0) (i : ℕ) (hi : i < q) :
    point c p i ≠ 0 := by
  intro e
  apply earlier_nonzero ne (i+1) hi
  rw [mulAt_step,e,mul_zero,zero_mul]

public lemma mulAt_small (h : Attracts c p q) : ‖mulAt c p q‖ < 1 := by
  obtain ⟨_,d,h⟩ := h.derivative
  rwa [mulAt, (state _ _ _).2.unique d]

public lemma residue_solution (u : mulAt c p q ≠ 1) (ne : mulAt c p q ≠ 0) :
    ∃ b : ℕ → ℂ, b q = b 0 ∧
      ∀ i < q, b i = 2 * point c p i * b (i+1) + 1 / point c p i := by
  let S (j) := ∑ i ∈ Finset.range j, mulAt c p i / point c p i
  let x := S q / (1-mulAt c p q)
  have u : 1-mulAt c p q ≠ 0 := sub_ne_zero.mpr u.symm
  refine ⟨fun i ↦ (x-S i)/mulAt c p i,?_,?_⟩
  · have z : S 0 = 0 := by simp [S]
    dsimp only
    rw [z,show mulAt c p 0 = 1 by rfl,div_one,sub_zero]
    unfold x
    field_simp
    ring
  · intro i hi
    have t := earlier_nonzero ne i hi.le
    have v := point_nonzero ne i hi
    have e : S (i+1) = S i + mulAt c p i / point c p i := Finset.sum_range_succ _ _
    dsimp only
    rw [mulAt_step,e]
    field_simp
    ring


public theorem balanced_transfer (hc : c ∈ M) (fix : (quad c)^[q] p = p)
    (sep : ∀ i < q, ¬ Esc c (point c p i)) (ne : mulAt c p q ≠ 0)
    {b : ℕ → ℂ} (close : b q = b 0)
    (step : ∀ i < q, b i = 2*point c p i*b (i+1) + 1/point c p i)
    (zero : (∑ i ∈ Finset.range q, b (i+1)) = 0) :
    let Q := differential q (point c p) b
    ∀ x, Esc c x → Q x + Q (-x) = (2*x)^2 * Q (quad c x) := by
  dsimp only
  intro x hx
  have he : Esc c (quad c x) := by
    obtain ⟨j,hj,h⟩ := ((eventually_ge_atTop (1:ℕ)).and
      ((hx.large hc).eventually (eventually_ge_atTop 3))).exists
    refine ⟨j-1,?_⟩
    rwa [← iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel hj]
  have h0 : x ≠ 0 := by
    rintro rfl
    exact not_critical_esc hc (by simpa [quad] using he)
  have neg : Esc c (-x) := Esc.back (by simpa [quad] using he)
  let F i := pole (point c p i) (b i) (quad c x)
  have eq (i) (hi : i ∈ Finset.range q) :
      pole (point c p i) (b i) x + pole (point c p i) (b i) (-x) =
        (2*x)^2 * (F (i+1) - b (i+1) / (quad c x - c)) := by
    have l := Finset.mem_range.mp hi
    have away {w : ℂ} (hw : Esc c w) : w ≠ point c p i := by
      intro e
      exact sep i l (e ▸ hw)
    unfold F
    rw [point_step,step i l]
    exact pole_step c _ h0 (point_nonzero ne i l) (away hx) (away neg)
  have rot : (∑ i ∈ Finset.range q, F (i+1)) = ∑ i ∈ Finset.range q, F i := by
    have u := Finset.sum_range_sub F q
    have e : F q = F 0 := by unfold F; rw [close,show point c p q = point c p 0 from fix]
    rw [e,sub_self,Finset.sum_sub_distrib] at u
    exact sub_eq_zero.mp u
  change differential q (point c p) b x + differential q (point c p) b (-x) =
    (2*x)^2 * differential q (point c p) b (quad c x)
  rw [differential,differential,← Finset.sum_add_distrib,Finset.sum_congr rfl eq,
    ← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_div,zero,zero_div,sub_zero,rot]
  rfl

public theorem transfer_residue (a : Attracts c p q) (ne : mulAt c p q ≠ 0) :
    ∃ b : ℕ → ℂ, b q = b 0 ∧
      (∀ i < q, b i = 2*point c p i*b (i+1) + 1/point c p i) ∧
      (∑ i ∈ Finset.range q, b (i+1)) ≠ 0 := by
  have u : mulAt c p q ≠ 1 := fun e ↦ (mulAt_small a).ne (by rw [e,norm_one])
  obtain ⟨b,close,step⟩ := residue_solution u ne
  refine ⟨b,close,step,fun zero ↦ no_invariant a b
    (balanced_transfer a.mem a.fix ?_ ne close step zero)⟩
  intro i hi h
  obtain ⟨d,pd,v⟩ := cycle_separated a i hi
  have t := v _ h
  rw [point,sub_self,norm_zero] at t
  exact pd.not_ge t

end
end MandelbrotArea.Periods
