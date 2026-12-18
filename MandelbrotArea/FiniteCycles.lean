module

public import MandelbrotArea.FinitePullback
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
# Periodic expansion for postcritically finite parameters

At a noncritical periodic point, one fixed disk supports arbitrarily
many inverse iterations. A shrinking multiplier would violate Schwarz's
estimate.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Transverse

variable {c x : ℂ} {S : Set ℂ} {R : ℝ} {g : ℂ → ℂ} {n m : ℕ}

namespace Marked
variable (h : Marked c S) (e : (quad c)^[n] x = x)
    (p : ∀ i < n, (quad c)^[i] x ≠ 0)
include h e p

public lemma pull_cycle (q : Sheet S x R g) :
    ∃ f, Sheet S x R f ∧ (orbit c x n).2 * deriv f 0 = deriv g 0 := by
  obtain ⟨f,k,l⟩ := h.iterates (show Sheet S ((quad c)^[n] x) R g by rwa [e]) p
  have t : (quad c)^[n] ∘ f =ᶠ[𝓝 (0:ℂ)] g := by
    filter_upwards [ball_mem_nhds _ k.pos] with z hz
    exact l _ hz
  have b := t.deriv_eq
  rw [deriv_comp _ (state c (f 0) n).2.differentiableAt
    (k.analytic 0 (mem_ball_self k.pos)).differentiableAt,k.base,(state _ _ _).2.deriv] at b
  exact ⟨f,k,b⟩

public theorem expansion (a : ‖x‖ ≤ 2) : 1 ≤ ‖(orbit c x n).2‖ := by
  obtain ⟨r,d⟩ := h.begin a
  let μ := (orbit c x n).2
  have b (k : ℕ) : ∃ f, Sheet S x r f ∧ μ^k * deriv f 0 = 1 := by
    induction k with
    | zero =>
      exact ⟨_,d,by rw [pow_zero,one_mul,((hasDerivAt_id' (0:ℂ)).const_add x).deriv]⟩
    | succ k ih =>
      obtain ⟨g,q,t⟩ := ih
      obtain ⟨f,u,v⟩ := h.pull_cycle e p q
      exact ⟨f,u,by rw [pow_succ,mul_assoc,v,t]⟩
  by_contra! l
  have o := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) l).mul_const (8/r)
  rw [zero_mul] at o
  obtain ⟨k,w⟩ := (o.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨f,q,t⟩ := b k
  have m := congrArg norm t
  rw [norm_mul,norm_pow,norm_one] at m
  exact w.not_ge (m.symm.trans_le
    (mul_le_mul_of_nonneg_left q.bound (by positivity)))

end Marked

@[expose] public def marks (c : ℂ) (n : ℕ) := (fun i ↦ critical i c) '' Iic n

public lemma bounded (l : m < n) (e : critical n c = -critical m c) (i : ℕ) (p : i ≤ n) :
    ‖critical i c‖ ≤ 2 := by
  obtain ⟨j,a,b⟩ := Finset.exists_max_image (Finset.range n) (fun i ↦ ‖critical i c‖)
    ⟨m,Finset.mem_range.mpr l⟩
  have u (k : ℕ) (v : k ≤ n) : ‖critical k c‖ ≤ ‖critical j c‖ := by
    rcases v.lt_or_eq with t|rfl
    · exact b k (Finset.mem_range.mpr t)
    · rw [e,norm_neg]
      exact b m (Finset.mem_range.mpr l)
  have v : ‖critical j c‖^2 ≤ 2*‖critical j c‖ := by
    have r := norm_sub_le (critical (j+1) c) c
    have t := u _ (show j+1 ≤ n from Finset.mem_range.mp a)
    have d : ‖c‖ ≤ ‖critical j c‖ := u 0 (by omega)
    rw [critical,add_sub_cancel_right,norm_pow] at r
    rw [critical] at t
    linarith
  exact (u i p).trans (by nlinarith)

public lemma marked (l : m < n) (e : critical n c = -critical m c) : Marked c (marks c n) := by
  refine ⟨(finite_Iic n).image _,⟨0,Nat.zero_le _,rfl⟩,?_,bounded l e 0 (Nat.zero_le _)⟩
  rintro _ ⟨i,hi,rfl⟩
  rcases (mem_Iic.mp hi).lt_or_eq with b|rfl
  · exact ⟨i+1,b,rfl⟩
  · exact ⟨m+1,l,by change critical (m+1) c = quad c (critical i c); rw [quad,e,neg_sq,critical]⟩

public lemma terminal_expansion (l : m < n) (e : critical n c = -critical m c)
    (p : ∀ i < n, critical i c ≠ 0) :
    1 ≤ ‖(orbit c (critical n c) (n-m)).2‖ := by
  have s (i : ℕ) (u : 0 < i) :
      (quad c)^[i] (critical n c) = critical (i+m) c := by
    rw [e,critical_eq,critical_eq,iterate_add_apply,← Nat.sub_add_cancel u,
      iterate_succ_apply,iterate_succ_apply,quad,neg_sq,quad]
  have d : (quad c)^[n-m] (critical n c) = critical n c := by
    rw [s _ (by omega),Nat.sub_add_cancel l.le]
  refine (marked l e).expansion d (fun i k ↦ ?_) (bounded l e _ le_rfl)
  rcases i.eq_zero_or_pos with rfl|u
  · rw [iterate_zero_apply,e]; exact neg_ne_zero.mpr (p _ l)
  · rw [s _ u]; exact p _ (by omega)

end Transverse

end
end MandelbrotArea.Periods.Renorm
