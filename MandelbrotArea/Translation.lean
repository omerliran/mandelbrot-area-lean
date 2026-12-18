module

public import MandelbrotArea.DiskShift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Moving the parameter inside the dynamical charts

If the quadratic parameter moves by h, each iterate contributes
the very same translation h in the original coordinates. The total
cost in the disk coordinates is bounded by the sum of the reciprocal
derivative norms. A separate translation may be made at the input.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


@[expose] public def weights (c : ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), ‖dyn c i‖⁻¹

public lemma weights_zero (c : ℂ) : weights c 0 = 1 := by simp [weights,dyn,orbit]

public lemma weights_step (c : ℂ) (n : ℕ) :
    weights c (n+1) = weights c n + ‖dyn c (n+1)‖⁻¹ :=
  Finset.sum_range_succ _ _

public lemma weights_mono (c : ℂ) : Monotone (weights c) :=
  monotone_nat_of_le_succ fun n ↦ by rw [weights_step]; simp

public lemma weights_one (c : ℂ) (n : ℕ) : 1 ≤ weights c n := by
  simpa [weights_zero] using weights_mono c (Nat.zero_le n)

public lemma weights_pos (c : ℂ) (n : ℕ) : 0 < weights c n :=
  zero_lt_one.trans_le (weights_one _ _)

@[expose] public def budget (c : ℂ) (t r s : ℝ) (i : ℕ) :=
  3 * (s+r*weights c i) / t

public lemma budget_mono (c : ℂ) {t r s : ℝ} (ht : 0 < t) (hr : 0 < r) :
    Monotone (budget c t r s) :=
  fun _ _ h ↦ div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (weights_mono c h) hr.le)) (by norm_num)) ht.le

namespace Charts
variable {c w u : ℂ} {n i : ℕ} {U V : Set ℂ} {φ ψ : ℂ → ℂ} (h : Charts c n U V φ ψ)
    {r s : ℝ}
include h

public lemma tail_pos : 0 < ‖deriv (tailChart c n U ψ) 0‖ :=
  norm_pos_iff.mpr (h.tail_inj.deriv_ne_zero isOpen_ball center_mem (h.tail_analytic _ center_mem))

public theorem translate (hw : dist w c < r) (hu : ‖u‖ < s)
    (room : budget c ‖deriv (tailChart c n U ψ) 0‖ r s n ≤ 1/4) (l : i ≤ n) :
    ∃ x : ℂ, ‖x‖ ≤ budget c ‖deriv (tailChart c n U ψ) 0‖ r s i ∧
      track c n U ψ i x = (quad w)^[i] (u+w) := by
  let t := ‖deriv (tailChart c n U ψ) 0‖
  have tp : 0 < t := h.tail_pos
  have rp := dist_nonneg.trans_lt hw
  have sp := (norm_nonneg _).trans_lt hu
  have b (j : ℕ) (e : j ≤ n) : budget c t r s j ≤ 1/4 :=
    (budget_mono c tp rp e).trans room
  induction i with
  | zero =>
    have q := b 0 (Nat.zero_le _)
    rw [budget,weights_zero,mul_one] at q
    have fix : track c n U ψ 0 0 = c := h.track_value 0
    obtain ⟨x,hx,e⟩ := chart_shift (h.track_analytic 0) (h.track_inj (Nat.zero_le _))
      (z := 0) (h := u+(w-c)) (s := 3*(s+r)/t) (by positivity) (by simpa using q) (by
        rw [h.track_deriv,norm_mul,show ‖dyn c 0‖ = 1 by simp [dyn,orbit],one_mul,
          show ‖deriv (tailChart c n U ψ) 0‖ = t from rfl,div_mul_cancel₀ _ tp.ne']
        rw [dist_eq_norm] at hw
        linarith [norm_add_le u (w-c)])
    refine ⟨x,by simpa only [budget,weights_zero,mul_one,norm_zero,zero_add,t] using hx,?_⟩
    rw [e,fix,iterate_zero_apply]
    ring
  | succ i ih =>
    obtain ⟨z,hz,e⟩ := ih (by omega)
    have d := norm_pos_iff.mpr (Return.dyn_before h.nonzero l)
    let step := 3*r/(t*‖dyn c (i+1)‖)
    have p : 0 < step := by unfold step; positivity
    have m : ‖z‖ + step ≤ budget c t r s (i+1) := by
      refine (add_le_add_left hz _).trans_eq ?_
      rw [budget,budget,weights_step]
      unfold step
      change 3 * (s + r * weights c i) / t + _ = _
      field_simp
      ring
    obtain ⟨x,hx,a⟩ := chart_shift (h.track_analytic (i+1)) (h.track_inj l)
      (z := z) (h := w-c) p.le (m.trans (b _ l)) (by
        rw [h.track_deriv,norm_mul,mul_comm ‖dyn c (i+1)‖]
        change _ < (3*r/(t*‖dyn c (i+1)‖))*(t*‖dyn c (i+1)‖)
        rw [div_mul_cancel₀ _ (by positivity),← dist_eq_norm]
        linarith)
    refine ⟨x,hx.trans m,?_⟩
    have v : track c n U ψ (i+1) z = quad c (track c n U ψ i z) := iterate_succ_apply' _ _ _
    rw [a,v,e,iterate_succ_apply',quad,quad]
    ring

end Charts

end
end MandelbrotArea.Periods.Renorm
