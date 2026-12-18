module

public import MandelbrotArea.DyadicDistortion
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The signed real returns and the complex derivatives

Identities of functions on real lines suffice. We differentiate the
two real lines separately and use uniqueness of the derivative to
recover both factors of the complex center derivative.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

@[expose] public def time (j : ℕ) := 2^j-1

public lemma time_succ (j : ℕ) : time j + 1 = 2^j := Nat.sub_add_cancel (Nat.two_pow_pos j)

public theorem conjugate (j : ℕ) (t u : ℝ) :
    (quad (-(t:ℂ)))^[time j] ((u:ℂ)+-(t:ℂ)) = (-1:ℂ)^(j+1)*(G j t u:ℂ) := by
  induction j generalizing u with
  | zero => simp [time,G]; ring
  | succ j ih =>
    have q : time (j+1) = time j + 1 + time j := by
      rw [time_succ,time,pow_succ]
      have := Nat.two_pow_pos j
      unfold time
      omega
    have z : ((-1:ℂ)^(j+1))^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    rw [q,iterate_add_apply,ih,iterate_succ_apply,quad,mul_pow,z,one_mul,
      ← Complex.ofReal_pow,ih,G,pow_succ (-1:ℂ) (j+1),Complex.ofReal_neg]
    ring

public theorem reflected (j : ℕ) (t : ℝ) :
    critical (time j) (-(t:ℂ)) = (-1:ℂ)^(j+1) * (p j t:ℂ) := by
  rw [critical_eq]
  simpa [p] using conjugate j t 0

public theorem dyn_norm (j : ℕ) (t : ℝ) :
    ‖dyn (-(t:ℂ)) (time j)‖ = |m j t 0| := by
  let c := -(t:ℂ)
  have v : HasDerivAt (fun z : ℂ ↦ (quad c)^[time j] (z+c)) (dyn c (time j)) (0:ℂ) := by
    have a := (state c (0+c) (time j)).2.comp 0 ((hasDerivAt_id' (0:ℂ)).add_const c)
    simpa [dyn,comp_def] using a
  rw [← Complex.ofReal_zero] at v
  have d := ((G_space j t 0).ofReal_comp).const_mul ((-1:ℂ)^(j+1))
  have eq : (fun y : ℝ ↦ (quad c)^[time j] (↑y+c)) =
      (fun y : ℝ ↦ (-1:ℂ)^(j+1)*(G j t y:ℂ)) := funext (conjugate j t)
  have h := v.comp_ofReal
  rw [eq] at h
  have r := congrArg norm (h.unique d)
  simpa [c] using r

public theorem param_norm (j : ℕ) (t : ℝ) :
    ‖deriv (critical (time j)) (-(t:ℂ))‖ = |H j t| := by
  have v := ((critical_entire (time j) (-(t:ℂ))).hasDerivAt.comp (t:ℂ)
    (hasDerivAt_id' (t:ℂ)).neg).comp_ofReal
  have d := (p_deriv j t).ofReal_comp.const_mul ((-1:ℂ)^(j+1))
  have h : (fun s : ℝ ↦ critical (time j) (-(s:ℂ))) =
      (fun s : ℝ ↦ (-1:ℂ)^(j+1) * (p j s:ℂ)) := funext (reflected j)
  simp only [comp_apply,mul_neg_one] at v
  rw [h] at v
  simpa using congrArg norm (v.unique d)

public theorem critical_zero (j : ℕ) (t : ℝ) :
    critical (time j) (-(t:ℂ)) = 0 ↔ p j t = 0 := by simp [reflected]

public theorem center_norm {j : ℕ} {t : ℝ} (s : History j t) :
    ‖centerDerivative (-(t:ℂ)) (time j)‖ = 2*m j t 0*H j t := by
  rw [centerDerivative,norm_mul,norm_mul,dyn_norm,param_norm,
    abs_of_pos s.slope,abs_of_pos s.speed]
  norm_num

public theorem period_minimal {j : ℕ} {t : ℝ} (s : History j t) (z : p j t = 0) :
    ∀ i < time j, critical i (-(t:ℂ)) ≠ 0 := by
  apply Return.exact_period ((critical_zero j t).2 z)
  intro i b l
  rw [time_succ] at l
  obtain ⟨u,h,q⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp l
  have d : i = time u := Nat.succ.inj (q.trans (time_succ u).symm)
  rw [d] at b ⊢
  have k := h.lt_of_ne (by rintro rfl; omega)
  exact mt (critical_zero u t).mp (s u k).1.ne'

end
end MandelbrotArea.Periods.Doubling
