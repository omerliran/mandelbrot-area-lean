module

public import MandelbrotArea.TransportUniform
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A parameter Taylor bound from signed prefixes
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits

namespace Translation

variable {T S : ℝ}

public lemma linear (h : Chain a n f) (c : ℂ) :
    deriv (critical n) a * (c-a) =
      deriv (chart a f n) 0 * ((c-a)/deriv f 0 * partialSum a (n+1)) := by
  have y := chain_regular h le_rfl
  have k := h.initial.regular
  rw [h.slope,partialSum,← ratio_up_to y]
  field_simp

namespace Light
variable (P : Light a n T S) (h : Chain a n f) (vt : ‖c-a‖ < T*‖deriv f 0‖)
include P h vt

public theorem translates (q : i ≤ n) :
    ∃ x, Near a T S ((c-a)/deriv f 0) (i+1) x ∧ chart a f i x = critical i c := by
  induction i with
  | zero =>
    have k : Near a T S ((c-a)/deriv f 0) 0 0 := by simp [Near,partialSum,cost]
    obtain ⟨x,l,t⟩ := P.move h q vt k
    rw [h.origin,show critical 0 a = a from rfl,add_sub_cancel] at t
    exact ⟨x,l,t⟩
  | succ i ih =>
    obtain ⟨x,l,t⟩ := ih (by omega)
    obtain ⟨y,u,j⟩ := P.move h q vt l
    refine ⟨y,u,?_⟩
    rw [j,chart_step,comp_apply,t,quad,show critical (i+1) c = critical i c ^ 2 + c from rfl]
    ring

public lemma nonzero (q : i < n) : critical i c ≠ 0 := by
  obtain ⟨x,m,y⟩ := P.translates h vt q.le
  rw [← y]
  have l : ‖(c-a)/deriv f 0‖ < T := by
    rwa [norm_div,div_lt_iff₀ (norm_pos_iff.mpr h.initial.regular)]
  exact avoid h q (mem_ball_zero_iff.mpr
    ((P.interior l (Nat.succ_le_succ q.le) m).trans_lt (by norm_num)))

public theorem taylor (q : ‖signedSum a n‖ = S) :
    ‖critical n c-critical n a-deriv (critical n) a*(c-a)‖ ≤
      7/32*‖dyn a n‖*‖deriv f 0‖*T*S := by
  obtain ⟨x,m,y⟩ := P.translates h vt le_rfl
  have l : ‖(c-a)/deriv f 0‖ < T := by
    rwa [norm_div,div_lt_iff₀ (norm_pos_iff.mpr h.initial.regular)]
  have v := P.interior l le_rfl m
  have b := P.current l le_rfl m
  rw [show ‖partialSum a (n+1)‖ = S from q] at b
  have e := (h.sheet le_rfl).growth_error (show ‖x‖ < 1/2 by linarith)
  let p := deriv (chart a f n) 0
  let u := (c-a)/deriv f 0 * partialSum a (n+1)
  rw [linear h c,← y,← h.origin]
  change ‖chart a f n x - chart a f n 0 - p*u‖ ≤ _
  rw [show chart a f n x - chart a f n 0 - p*u =
        (chart a f n x - chart a f n 0 - p*x) + p*(x-u) by ring]
  have d : ‖x-u‖ ≤ T*S/8 := le_trans m (P.error le_rfl)
  refine (norm_add_le _ _).trans ((add_le_add e
    ((norm_mul p _).trans_le (mul_le_mul_of_nonneg_left d (norm_nonneg p)))).trans ?_)
  have i := pow_le_pow_left₀ (norm_nonneg _) b 2
  have k := mul_pos P.delta P.slope
  have j : 10*‖x‖^2 + T*S/8 ≤ 7/32*T*S := by
    linarith only [i,k,mul_le_mul_of_nonneg_left P.end_small k.le]
  have r := mul_le_mul_of_nonneg_left j (norm_nonneg p)
  unfold p at *
  rw [h.slope,norm_mul] at r ⊢
  linarith only [r]

end Light

end Translation

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
