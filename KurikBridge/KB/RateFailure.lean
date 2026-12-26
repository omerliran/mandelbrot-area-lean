module

public import KB.RateRadius
public import KB.RatePolesObserver

/-!
# Normalize a failed block estimate

Failure of the uniform contraction would provide a sequence of
differentials with a single observer for all inverse-branch tests.
Every input is a scalar multiple of a push of the three-pole seed.
-/

@[expose] public section
noncomputable section
open Set Function MeasureTheory Metric Filter
open MLC.Quad (push)
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

variable {c L : ℂ} {N : ℕ} {Q : ℂ → ℂ}

theorem Witness.mul_left (h : Witness c N L Q) (x₀ : ℂ) :
    Witness c N (x₀ * L) (fun w => x₀ * Q w) := by
  obtain ⟨a, ha, hx, hv, he⟩ := h
  refine ⟨fun i => x₀ * a i, ?_, ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum, ha, mul_zero]
  · simp only [mul_assoc, ← Finset.mul_sum, hx, mul_zero]
  · simp only [mul_assoc, ← Finset.mul_sum, hv]
  · intro z hz
    simp only [he z hz, kernel, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => (mul_div_assoc _ _ _).symm)

theorem mass_mul_left (a : ℂ) (Q : ℂ → ℂ) :
    mass (fun w => a * Q w) = ‖a‖ * mass Q := by
  simp only [mass, norm_mul, integral_const_mul]

theorem iterate_mul_left (c a : ℂ) (Q : ℂ → ℂ) (T : ℕ) :
    (push c)^[T] (fun w => a * Q w) = fun w => a * (push c)^[T] Q w := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    funext w
    simp only [push, mul_add, mul_div_assoc]

namespace Phases
variable (P : Phases c)

theorem unit_counterexample {d : ℕ} {κ : ℝ} (hf : ¬ P.BlockLoss d κ) :
    ∃ (n : ℕ) (L : ℂ) (Q : ℂ → ℂ), 3 ≤ n ∧ Witness c (P.p n) L Q ∧
      Integrable Q ∧ mass Q = 1 ∧
      κ < mass ((push c)^[P.p (n+d) - P.p n] Q) := by
  unfold BlockLoss at hf
  push Not at hf
  obtain ⟨n, hn, hf⟩ := hf
  let R := advancing c (P.p n)
  have hw : Witness c (P.p n) (-(c^2)) R :=
    P.advancing_witness (hn.trans ((strictMono_nat_of_lt_succ P.lt).id_le n))
  obtain ⟨hm, hi, _⟩ := P.advancing_data (P.p n)
  rw [P.advance_between hn (Nat.le_add_right n d)] at hf
  have hp : 0 < mass R := by
    have h0 : 0 ≤ mass R := integral_nonneg (fun z => norm_nonneg (R z))
    refine h0.lt_of_ne (fun he => ?_)
    have hs := hf.trans_le (iterate_push_data c hm hi _).2.2
    change κ * mass R < mass R at hs
    rw [← he, mul_zero] at hs
    exact (lt_irrefl _ hs)
  let a : ℂ := (mass R : ℂ)⁻¹
  have ha : ‖a‖ = (mass R)⁻¹ := by
    simp only [a, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  refine ⟨n, _, _, hn, hw.mul_left a, hi.const_mul a, ?_, ?_⟩
  · rw [mass_mul_left, ha, inv_mul_cancel₀ hp.ne']
  · rw [iterate_mul_left, mass_mul_left, ha, lt_inv_mul_iff₀ hp, mul_comm]
    exact hf

end Phases
end MandelbrotArea.Kurik.Rate
