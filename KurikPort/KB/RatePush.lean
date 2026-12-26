module

public import KB.RateBase

/-!
# Conservation of the finite pairing

Pushing a simple pole one step gives poles at its image and the critical
value. The critical value term enforces the zero total residue. Its velocity
is 1, which also cancels the additive 1 in the derivative recurrence.
-/

public section

open Set MeasureTheory Function Metric
open scoped Classical
open MLC.Quad (push rt rt_sq)

namespace MandelbrotArea.Kurik.Rate

variable {c z : ℂ} {N : ℕ}

@[simp] theorem x_zero (c : ℂ) : x c 0 = 0 := rfl

theorem x_succ (c : ℂ) (i : ℕ) : x c (i+1) = x c i ^ 2 + c := by
  rw [x, iterate_succ_apply']
  rfl

@[simp] theorem x_one (c : ℂ) : x c 1 = c := by simp [x_succ]

theorem diff_x (i : ℕ) : Differentiable ℂ (fun c => x c i) := by
  induction i with
  | zero => exact differentiable_const _
  | succ i ih => simp_rw [x_succ]; exact (ih.pow 2).add differentiable_id

@[simp] theorem v_zero (c : ℂ) : v c 0 = 0 := by simp [v]

theorem v_succ (c : ℂ) (i : ℕ) : v c (i+1) = 2 * x c i * v c i + 1 := by
  have d := ((diff_x i c).hasDerivAt.pow 2).add (hasDerivAt_id' c)
  unfold v
  simp_rw [x_succ]
  simpa using! d.deriv

@[simp] theorem v_one (c : ℂ) : v c 1 = 1 := by simp [v_succ]

private lemma push_pole {w b : ℂ} (hw : w ≠ 0) (h₁ : w - b ≠ 0)
    (h₂ : w + b ≠ 0) (a : ℂ) :
    a / (w - b) / (2 * w)^2 + a / (-w - b) / (2 * -w)^2 =
      a / (2 * b) * (1 / (w^2 - b^2) - 1 / w^2) := by
  rw [show -w-b = -(w+b) by ring, show w^2-b^2 = (w-b)*(w+b) by ring]
  by_cases h : b = 0
  · simp [h]; ring
  field_simp
  ring

private lemma residue_vector (r : Fin N → ℂ) (j : Fin (N+1)) :
    ∃ a : Fin (N+1) → ℂ, ∀ W : Fin (N+1) → ℂ,
      (∑ i, a i * W i) = ∑ i : Fin N, r i * (W i.succ - W j) := by
  let b : Fin (N+1) → ℂ := Fin.cons 0 r
  refine ⟨fun i => b i - if i = j then ∑ k, r k else 0, fun W => ?_⟩
  simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, mul_sub]
  rw [Finset.sum_ite_eq' _ j, ite_eq_left (Finset.mem_univ _), ← Finset.sum_mul,
    Fin.sum_univ_succ]
  simp [b]

private lemma pole_advance (c : ℂ) (a : Fin N → ℂ)
    (h : z ∉ marks c (N+1)) (hN : 0 < N) :
    push c (kernel (fun i : Fin N => x c i.val) a) z =
      ∑ i : Fin N, a i / (2 * x c i.val) *
        (1 / (z - x c (i.val+1)) - 1 / (z-c)) := by
  let w := rt c z
  have hw : w^2 = z - c := rt_sq _ _
  have w0 : w ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 2 ≠ 0)] at hw
    exact h ⟨⟨1, by omega⟩, (x_one c).trans (sub_eq_zero.mp hw.symm).symm⟩
  have e (i : Fin N) : x c (i.val+1) ≠ z := fun hi => h ⟨i.succ, hi⟩
  unfold push kernel
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have f : w^2 ≠ x c i.val ^ 2 := by
    intro d
    apply e i
    rw [x_succ, ← d, hw, sub_add_cancel]
  have u : w - x c i.val ≠ 0 := sub_ne_zero.mpr fun hu => f (congrArg (· ^ 2) hu)
  have r : w + x c i.val ≠ 0 := by
    intro hr
    apply f
    rw [eq_neg_of_add_eq_zero_left hr, neg_sq]
  have ez : z - x c (i.val+1) = w^2 - x c i.val ^ 2 := by rw [x_succ, hw]; ring
  rw [ez, ← hw]
  exact push_pole w0 u r _

/-- Advancing the poles preserves the velocity pairing. -/
theorem Witness.advance {L : ℂ} {Q : ℂ → ℂ}
    (h : Witness c N L Q) (hN : 0 < N) (hne : ∀ i : ℕ, 0 < i → x c i ≠ 0) :
    Witness c (N+1) L (push c Q) := by
  obtain ⟨a, _, ha, hL, he⟩ := h
  let j : Fin (N+1) := ⟨1, by omega⟩
  let r : Fin N → ℂ := fun i => a i / (2 * x c i.val)
  obtain ⟨b, hb⟩ := residue_vector r j
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · simpa using hb (fun _ => 1)
  · rw [hb]
    refine Eq.trans (b := ∑ i, a i * x c i.val / 2) ?_ (by rw [← Finset.sum_div, ha, zero_div])
    refine Finset.sum_congr rfl fun i _ => ?_
    change r i * (x c (i.val+1) - x c 1) = _
    rw [x_succ, x_one, add_sub_cancel_right]
    by_cases H : x c i.val = 0
    · simp [r,H]
    unfold r
    field_simp
  · rw [hb, ← hL]
    refine Finset.sum_congr rfl fun i _ => ?_
    change r i * (v c (i.val+1) - v c 1) = _
    rw [v_succ, v_one, add_sub_cancel_right]
    by_cases H : i.val = 0
    · simp [r,H]
    have xx := hne _ (Nat.pos_of_ne_zero H)
    unfold r
    field_simp
  · intro z hz
    have pre {w : ℂ} (e : w ^ 2 = z - c) : w ∉ marks c N := by
      rintro ⟨i, rfl⟩
      exact hz ⟨i.succ, (x_succ c i.val).trans (by rw [e, sub_add_cancel])⟩
    have pe : push c Q z = push c (kernel (fun i : Fin N => x c i.val) a) z := by
      unfold push
      rw [he _ (pre (rt_sq c z)), he _ (pre (by rw [neg_sq, rt_sq]))]
    rw [pe, pole_advance c a hz hN]
    unfold kernel
    simp_rw [div_eq_mul_inv]
    have hj : x c j.val = c := x_one c
    rw [hb]
    simp only [hj, one_mul, r, div_eq_mul_inv]
    rfl

theorem Witness.iterate {L : ℂ} {Q : ℂ → ℂ}
    (h : Witness c N L Q) (hN : 0 < N) (hne : ∀ i : ℕ, 0 < i → x c i ≠ 0)
    (t : ℕ) : Witness c (N+t) L ((push c)^[t] Q) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [iterate_succ_apply']
    exact ih.advance (by omega) hne

end MandelbrotArea.Kurik.Rate
