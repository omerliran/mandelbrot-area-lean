module

public import MandelbrotArea.DiskComparison
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A coverage threshold in dynamical coordinates

The test uses the conformal radius, the critical value of the
return and two finite sums, with and without the phases of the
inverse derivatives. It needs no parameter-space regularity assumption.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


public lemma ratio_up_to {c : ℂ} {n : ℕ} (d : dyn c n ≠ 0) :
    deriv (critical n) c / dyn c n = ∑ i ∈ Finset.range (n+1), (dyn c i)⁻¹ := by
  induction n with
  | zero => simp [critical,dyn,orbit]
  | succ n ih =>
    have b := Return.dyn_before d (Nat.le_succ _)
    rw [Finset.sum_range_succ,← ih b,param_succ,add_div,one_div]
    congr 1
    rw [div_eq_div_iff d b,dyn_succ]
    ring

public lemma parameter_upper {c : ℂ} {n : ℕ} (d : dyn c n ≠ 0) :
    ‖deriv (critical n) c‖ ≤ ‖dyn c n‖ * weights c n := by
  rw [mul_comm,← div_le_iff₀ (norm_pos_iff.mpr d),← norm_div,ratio_up_to d]
  simpa [weights] using norm_sum_le (Finset.range (n+1)) (fun i ↦ (dyn c i)⁻¹)

@[expose] public def Deep (c : ℂ) (n : ℕ) (R : ℝ) :=
  4096*‖critical n c‖*(‖dyn c n‖ * weights c n)^2 < R*‖deriv (critical n) c‖^2

public theorem deep_iff {c : ℂ} {n : ℕ} {R : ℝ} (d : dyn c n ≠ 0) :
    Deep c n R ↔
      4096*‖critical n c‖*(weights c n)^2 <
        R*‖∑ i ∈ Finset.range (n+1), (dyn c i)⁻¹‖^2 := by
  rw [Deep,← ratio_up_to d,norm_div,div_pow,← mul_div_assoc,
    lt_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr d))]
  ring_nf

namespace Deep

variable {c : ℂ} {n : ℕ} {R : ℝ} (h : Deep c n R) (d : dyn c n ≠ 0) (p : 0 < R)
include h

public lemma regular : 0 < ‖deriv (critical n) c‖ := by
  by_contra! k
  have e := (norm_nonneg _).antisymm k
  unfold Deep at h
  rw [← e,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
  exact (by positivity : 0 ≤ 4096*‖critical n c‖*(‖dyn c n‖ * weights c n)^2).not_gt h

include d p

public theorem small : 4096*‖critical n c‖ < R := by
  have l := pow_le_pow_left₀ (norm_nonneg _) (parameter_upper d) 2
  have y := mul_pos (norm_pos_iff.mpr d) (weights_pos c n)
  exact (mul_lt_mul_iff_left₀ (sq_pos_of_pos y)).mp
    (lt_of_lt_of_le h (mul_le_mul_of_nonneg_left l p.le))

public lemma comparison (nz : critical n c ≠ 0) :
    0 < Return.radius c n ∧ 2*Return.radius c n < allowed c n R ∧
    ‖deriv (critical n) c‖ * Return.radius c n = 2*‖critical n c‖ ∧
    R*(2*Return.radius c n)^2 < ‖critical n c‖ * allowed c n R ^2 := by
  have u := h.regular
  have v := norm_pos_iff.mpr d
  have a := norm_pos_iff.mpr nz
  have t := weights_pos c n
  have rp : 0 < allowed c n R := by unfold allowed; positivity
  have b := h.small d p
  have e : R*(2*Return.radius c n)^2 < ‖critical n c‖ * allowed c n R ^2 := by
    unfold Return.radius allowed
    field_simp
    unfold Deep at h
    linarith
  refine ⟨by unfold Return.radius; positivity,?_,by rw [Return.radius,mul_div_cancel₀ _ u.ne'],e⟩
  apply lt_of_pow_lt_pow_left₀ 2 rp.le
  exact (mul_lt_mul_iff_right₀ p).mp (e.trans (mul_lt_mul_of_pos_right (by linarith)
    (sq_pos_of_pos rp)))

end Deep

namespace Charts
variable {c : ℂ} {n : ℕ} {U V : Set ℂ} {φ ψ : ℂ → ℂ} (h : Charts c n U V φ ψ)
include h

public theorem deep_center (l : Deep c n ‖deriv ψ 0‖) (nz : critical n c ≠ 0) :
    ∃ C : ↑components, period C = n+1 ∧ dist c (central C).val ≤ Return.radius c n ∧
      score c C ≤ (288*‖dyn c (n+1)‖)^2 := by
  obtain ⟨p,q,r,s⟩ := l.comparison h.nonzero h.target_pos nz
  exact h.parameter_disk.score_bound p q r s

end Charts

end
end MandelbrotArea.Periods.Renorm
