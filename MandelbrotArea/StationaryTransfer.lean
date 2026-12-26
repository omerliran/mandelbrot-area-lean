module

public import MandelbrotArea.SheetBasis
public import MandelbrotArea.PushGain
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Invariant quadratic differentials at stationary repelling cycles

The cyclic residue solution has zero sum when the marked system is
singular. Summing the two inverse contributions then cancels the
critical-value term, even for parameters outside the Mandelbrot set.
-/

open Filter MeasureTheory

namespace MandelbrotArea.Periods.Stationary

/-- Keeping the correction outside the squared derivative also gives
the polynomial identity at the critical point. -/
private lemma two_poles {a x : ℂ} (c t : ℂ) (nz : a ≠ 0) (left : x ≠ a) (right : -x ≠ a) :
    pole a (2*a*t+1/a) x + pole a (2*a*t+1/a) (-x) + 4*t =
      (2*x)^2 * pole (quad c a) t (quad c x) := by
  have u := sub_ne_zero.mpr left
  have v := sub_ne_zero.mpr right
  have w : x^2-a^2 ≠ 0 := sub_ne_zero.mpr fun h ↦
    (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim left fun e ↦ right (neg_eq_iff_eq_neg.mpr e)
  unfold pole quad
  rw [add_sub_add_right_eq_sub]
  field_simp
  ring

/-- A balanced cyclic residue solution transfers pointwise wherever both
source points avoid the cycle. This includes the critical point. -/
public theorem transfer_at {c z x : ℂ} {q : ℕ} {b : ℕ → ℂ}
    (fix : point c z q = z) (ne : mulAt c z q ≠ 0) (close : b q = b 0)
    (step : ∀ i < q, b i = 2*point c z i*b (i+1) + 1/point c z i)
    (zero : (∑ i ∈ Finset.range q, b (i+1)) = 0)
    (left : ∀ i < q, x ≠ point c z i) (right : ∀ i < q, -x ≠ point c z i) :
    differential q (point c z) b x + differential q (point c z) b (-x) =
      (2*x)^2 * differential q (point c z) b (quad c x) := by
  let F i := pole (point c z i) (b i) (quad c x)
  have rot : (∑ i ∈ Finset.range q, F (i+1)) = ∑ i ∈ Finset.range q, F i := by
    have u := Finset.sum_range_sub F q
    have e : F q = F 0 := by unfold F; rw [close,fix]; rfl
    rw [e,sub_self,Finset.sum_sub_distrib] at u
    exact sub_eq_zero.mp u
  have total :
      (∑ i ∈ Finset.range q, (pole (point c z i) (b i) x +
        pole (point c z i) (b i) (-x) + 4*b (i+1))) =
      ∑ i ∈ Finset.range q, (2*x)^2 * F (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have l := Finset.mem_range.mp hi
    unfold F
    rw [point_step,step i l]
    exact two_poles c _ (point_nonzero ne i l) (left i l) (right i l)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,zero,
    mul_zero,add_zero,← Finset.mul_sum,rot] at total
  exact total

/-- At a singular marked repelling cycle the cyclic residues have zero
sum and give an invariant differential away from the cycle and its negative. -/
public theorem transfer_pointwise {c z : ℂ} {n : ℕ} (e : ExactMark c z (n+1))
    (h : 1 < ‖mulAt c z (n+1)‖)
    (s : ¬ Function.Bijective (fderiv ℂ (cycleSystem n) (c,z))) :
    ∃ b : ℕ → ℂ, b (n+1) = b 0 ∧
      (∀ i < n+1, b i = 2*point c z i*b (i+1) + 1/point c z i) ∧
      (∑ i ∈ Finset.range (n+1), b (i+1)) = 0 ∧
      ∀ x : ℂ, (∀ i < n+1, x ≠ point c z i) → (∀ i < n+1, -x ≠ point c z i) →
        differential (n+1) (point c z) b x + differential (n+1) (point c z) b (-x) =
          (2*x)^2 * differential (n+1) (point c z) b (quad c x) := by
  have one : mulAt c z (n+1) ≠ 1 := fun a ↦ h.ne' (by rw [a,norm_one])
  have ne := norm_pos_iff.mp (zero_lt_one.trans h)
  obtain ⟨b,close,step⟩ := residue_solution one ne
  have zero : (∑ i ∈ Finset.range (n+1), b (i+1)) = 0 := by
    by_contra nonzero
    exact s (regular_with_residue one ne close step nonzero)
  exact ⟨b,close,step,zero,fun _ ↦ transfer_at e.1 ne close step zero⟩

/-- The invariant differential in the almost-everywhere transfer formulation. -/
public theorem transfer {c z : ℂ} {n : ℕ} (e : ExactMark c z (n+1))
    (h : 1 < ‖mulAt c z (n+1)‖)
    (s : ¬ Function.Bijective (fderiv ℂ (cycleSystem n) (c,z))) :
    ∃ b : ℕ → ℂ, b (n+1) = b 0 ∧
      (∀ i < n+1, b i = 2*point c z i*b (i+1) + 1/point c z i) ∧
      (∑ i ∈ Finset.range (n+1), b (i+1)) = 0 ∧
      Pushforward.Sends c (differential (n+1) (point c z) b)
        (differential (n+1) (point c z) b) := by
  obtain ⟨b,close,step,zero,identity⟩ := transfer_pointwise e h s
  refine ⟨b,close,step,zero,?_⟩
  have left : ∀ᵐ x : ℂ ∂volume, ∀ i, x ≠ point c z i :=
    ae_all_iff.mpr fun _ ↦ Pushforward.ae_different _
  have right : ∀ᵐ x : ℂ ∂volume, ∀ i, x ≠ -point c z i :=
    ae_all_iff.mpr fun _ ↦ Pushforward.ae_different _
  filter_upwards [left,right] with x l r
  exact identity x (fun i _ ↦ l i) (fun i _ hx ↦ r i (neg_eq_iff_eq_neg.mp hx))

end MandelbrotArea.Periods.Stationary
