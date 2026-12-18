module

public import MandelbrotArea.CubicOrbit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exponential decay wins against every polynomial on the attracting locus

The trapping disk is used for a subsequence of complete periods.
A single polynomial bound handles all the intervening indices.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

public theorem polynomial_decay (h : Attracts c z m) (s : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n:ℝ)+1)^s * ‖dyn c n‖) atTop (𝓝 0) := by
  obtain ⟨R,b,hR,hb,u,t,d⟩ := trap h
  obtain ⟨μ,hd,hu⟩ := h.derivative
  obtain ⟨N,w⟩ := critical_approach h.fix hd hu hR
  have bound (i : ℕ) : ‖dyn c (m*i+N)‖ ≤ b^i*‖dyn c N‖ := by
    induction i with
    | zero => simp
    | succ i ih =>
      have k : critical (m*i+N) c ∈ closedBall z R := by
        rw [critical_eq,iterate_add_apply,iterate_mul]
        exact t.iterate i (ball_subset_closedBall w)
      rw [Nat.mul_succ,add_comm (m*i),add_assoc,dyn_add,norm_mul,pow_succ',mul_assoc]
      exact mul_le_mul (d _ k) ih (norm_nonneg _) hb.le
  let C := ((2*m+N+1:ℕ):ℝ)
  have a := (tendsto_pow_const_mul_const_pow_of_lt_one s hb.le u).const_mul
    (C^s*4^m*‖dyn c N‖)
  rw [mul_zero] at a
  apply tendsto_order.2
  constructor
  · intro y hy
    exact Eventually.of_forall fun n ↦ hy.trans_le (by positivity)
  intro y hy
  obtain ⟨i,hi⟩ := eventually_atTop.1 (a.eventually (gt_mem_nhds hy))
  filter_upwards [eventually_ge_atTop (N+m*(i+1))] with n hn
  let w := (n-N)%m
  let j := (n-N)/m
  have l : i+1 ≤ j := (Nat.le_div_iff_mul_le h.pos).mpr (by rw [mul_comm]; omega)
  have m0 : w ≤ m := (Nat.mod_lt _ h.pos).le
  have e : w+(m*j+N)=n := by
    rw [← add_assoc,Nat.mod_add_div]
    omega
  have f : (n:ℝ)+1 ≤ C*j := by
    unfold C
    have x : n+1 ≤ (2*m+N+1)*j := by
      have a : m+N+1 ≤ (m+N+1)*j := Nat.le_mul_of_pos_right _ (by omega)
      rw [show 2*m+N+1 = m+(m+N+1) by omega,add_mul]
      omega
    exact_mod_cast x
  have D : ‖dyn c n‖ ≤ 4^m*(b^j*‖dyn c N‖) := by
    rw [← e]
    exact (dyn_bound h.mem (m*j+N) w).trans
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) m0) (bound j) (norm_nonneg _) (by positivity))
  refine lt_of_le_of_lt ?_ (hi j (by omega))
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) f s) D (norm_nonneg _)
    (by unfold C; positivity)).trans
  rw [mul_pow]
  exact le_of_eq (by ring)

end
end MandelbrotArea.Periods.Renorm.Visits
