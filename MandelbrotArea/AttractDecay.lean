module

public import MandelbrotArea.TrappingPhase
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Decay of the derivative on the attracted critical orbit

A single entrance in a trapping disk suffices. Between multiples
of the period the orbit stays in the escape disk, giving a bound
independent of the number of completed periods.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


public lemma dyn_add (c : ℂ) (n k : ℕ) :
    dyn c (k+n) = deriv ((quad c)^[k]) (critical n c) * dyn c n := by
  have d := (state c c (k+n)).2.deriv
  rw [iterate_add,deriv_comp _ (state _ _ _).2.differentiableAt
    (state _ _ _).2.differentiableAt,(state c c n).2.deriv,← critical_eq] at d
  exact d.symm

public lemma dyn_bound {c : ℂ} (h : c ∈ M) (n k : ℕ) :
    ‖dyn c (k+n)‖ ≤ 4^k*‖dyn c n‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add,dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,pow_succ',
      mul_assoc (4:ℝ)]
    exact mul_le_mul (by linarith [critical_bound h (k+n)]) ih (norm_nonneg _) (by norm_num)

public theorem attracts_decay {c p : ℂ} {m : ℕ} (h : Attracts c p m) :
    Tendsto (fun n ↦ ‖dyn c n‖) atTop (𝓝 0) := by
  obtain ⟨R,b,hR,hb,u,t,d⟩ := trap h
  obtain ⟨μ,hd,hu⟩ := h.derivative
  obtain ⟨N,w⟩ := critical_approach h.fix hd hu hR
  have bound (i : ℕ) : ‖dyn c (m*i+N)‖ ≤ b^i*‖dyn c N‖ := by
    induction i with
    | zero => simp
    | succ i ih =>
      have k : critical (m*i+N) c ∈ closedBall p R := by
        rw [critical_eq,iterate_add_apply,iterate_mul]
        exact t.iterate i (ball_subset_closedBall w)
      rw [Nat.mul_succ,add_comm (m*i),add_assoc,dyn_add,norm_mul,pow_succ',mul_assoc]
      exact mul_le_mul (d _ k) ih (norm_nonneg _) hb.le
  have z := ((tendsto_pow_atTop_nhds_zero_of_lt_one hb.le u).mul_const
    ‖dyn c N‖).const_mul (4^m)
  rw [zero_mul,mul_zero] at z
  apply tendsto_order.2
  constructor
  · intro y hy
    exact Eventually.of_forall (fun i ↦ hy.trans_le (norm_nonneg _))
  intro y hy
  obtain ⟨i,hi⟩ := eventually_atTop.1 (z.eventually (gt_mem_nhds hy))
  filter_upwards [eventually_ge_atTop (N+m*i)] with n hn
  let w := (n-N)%m
  let j := (n-N)/m
  have l : i ≤ j := (Nat.le_div_iff_mul_le h.pos).mpr (by rw [mul_comm]; omega)
  have m0 : w ≤ m := (Nat.mod_lt _ h.pos).le
  have e : w+(m*j+N)=n := by
    rw [← add_assoc,Nat.mod_add_div]
    omega
  rw [← e]
  exact (dyn_bound h.mem (m*j+N) w).trans_lt
    ((mul_le_mul (pow_le_pow_right₀ (by norm_num) m0) (bound j) (norm_nonneg _)
      (by positivity)).trans_lt (hi j l))

end
end MandelbrotArea.Periods.Renorm
