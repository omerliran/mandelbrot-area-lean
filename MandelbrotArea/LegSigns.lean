module

public import MandelbrotArea.FirstHit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Transporting signs from one side of a center

A critical relation of period i forces visits j and j+i to agree
to first order. Thus they have the same sign on the left, even if
the common value at the center vanishes.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

variable {c a x : ℝ} {q i j : ℕ}

public lemma u_ne (z : Q a i = 0) (p : 0 < i) : u a i ≠ 0 := by
  have h : critical (i-1) (a:ℂ) = 0 := by rw [crit_Q,Nat.sub_add_cancel p,z,Complex.ofReal_zero]
  have l := center_simple h
  rw [← coe_u,Nat.sub_add_cancel p,Complex.ofReal_ne_zero] at l
  exact l

public lemma left_value (z : Q a i = 0) (p : 0 < u a i*x) :
    ∀ᶠ t in 𝓝[<] a, Q t i*x < 0 := by
  have h := ((diff a i).tendsto_slope.mono_left (nhdsLT_le_nhdsNE a)).mul_const x
  filter_upwards [h.eventually (lt_mem_nhds p),self_mem_nhdsWithin] with t ht v
  change t < a at v
  change 0 < slope (fun t ↦ Q t i) a t * x at ht
  rw [slope_def_field,z,sub_zero,div_mul_eq_mul_div,lt_div_iff_of_neg (sub_neg.mpr v),
    zero_mul] at ht
  exact ht

public lemma eventually_agree (p : 0 < j)
    (z : Q a i = Q a j) (v : u a i = u a j) :
    ∀ᶠ t in 𝓝[<] a, 0 < Q t i * Q t j := by
  by_cases y : Q a j = 0
  · have t : 0 < u a j*u a j := mul_self_pos.mpr (u_ne y p)
    filter_upwards [left_value (z.trans y) (show 0 < u a i*u a j by rwa [v]),
      left_value y t] with w hw hv
    have m := mul_pos_of_neg_of_neg hw hv
    rw [show Q w i*u a j*(Q w j*u a j)=Q w i*Q w j*(u a j)^2 by ring] at m
    exact pos_of_mul_pos_left m (sq_nonneg _)
  · have b : 0 < Q a i*Q a j := by rw [z]; exact mul_self_pos.mpr y
    exact ((continuous_Q i).mul (continuous_Q j)).continuousWithinAt
      |>.eventually (lt_mem_nhds b)

namespace Leg

variable (h : Leg c a q)
include h

public lemma sign (p : 0 < i) (l : i ≤ q) (v : x ∈ Ico c a) : 0 < Q c i*Q x i := by
  by_contra! t
  have a1 : 0 < Q c i*Q c i :=
    mul_self_pos.mpr (h.free c ⟨le_rfl,h.lt⟩ i p l)
  have k : Continuous (fun y ↦ Q c i*Q y i) := continuous_const.mul (continuous_Q i)
  obtain ⟨y,hy,e⟩ := intermediate_value_Icc' v.1 k.continuousOn
    (show (0:ℝ) ∈ Icc (Q c i*Q x i) (Q c i*Q c i) from ⟨t,a1.le⟩)
  exact mul_ne_zero (h.free c ⟨le_rfl,h.lt⟩ i p l)
    (h.free y ⟨hy.1,hy.2.trans_lt v.2⟩ i p l) e

public lemma d_sign (p : 0 < i) (l : i ≤ q) (v : x ∈ Ico c a) : 0 < d c i*d x i := by
  induction i,p using Nat.le_induction with
  | base => simp [d_one]
  | succ i p ih =>
    rw [d_next _ p,d_next _ p]
    linarith [mul_pos (h.sign p (Nat.le_of_succ_le l) v) (ih (Nat.le_of_succ_le l))]

public lemma matching (k : Hit a i) (p : 0 < j) (l : j+i ≤ q) : 0 < Q c (j+i)*Q c j := by
  obtain ⟨z,v⟩ := k.repeated p
  obtain ⟨t,b,d⟩ := ((eventually_agree p z v).and
    (eventually_mem_set.mpr (Ico_mem_nhdsLT h.lt))).exists
  exact pos_trans (pos_trans (h.sign (by omega) l d) b)
    (pos_swap (h.sign p (by omega) d))

public lemma orientation (k : Hit a i) (l : i ≤ q) : Q c i*d c i < 0 := by
  have e : 0 < d a i*d a i := mul_self_pos.mpr (right_ne_zero_of_mul k.positive.ne')
  have near : ∀ᶠ t in 𝓝[<] a, 0 < d t i*d a i :=
    ((continuous_d i).mul continuous_const).continuousWithinAt |>.eventually (lt_mem_nhds e)
  obtain ⟨t,neg,v,ht⟩ := ((left_value k.vanishes k.positive).and
    (near.and (eventually_mem_set.mpr (Ico_mem_nhdsLT h.lt)))).exists
  have b := pos_negative (h.sign k.pos l ht) neg
  have w := pos_trans (h.d_sign k.pos l ht) v
  rw [mul_comm] at b ⊢
  exact pos_negative w b

end Leg

end RealBounds

end
end MandelbrotArea.Periods.Renorm
