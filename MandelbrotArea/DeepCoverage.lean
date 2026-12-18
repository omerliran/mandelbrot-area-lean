module

public import MandelbrotArea.DeepReturn
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Coverage from sufficiently deep quadratic-like returns

The condition involves only data at the parameter itself and
allows cancellation in the inverse derivatives. A uniform score
bound results even when the absolute sums of inverse derivatives
are unbounded and the restriction periods have unbounded ratios.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Charts
variable {c : ℂ} {n : ℕ} {U V : Set ℂ} {φ ψ : ℂ → ℂ} (h : Charts c n U V φ ψ)
    (s : U ⊆ V) (l : 4096*‖critical n c‖ ≤ ‖deriv ψ 0‖)
include h s l

public theorem central : ‖inclusion φ ψ 0‖ ≤ 1/1024 := by
  have t := Univalent.lower h.target.analytic h.target.bij.injOn
    (mem_ball_zero_iff.mp (h.inclusion_maps s center_mem))
  rw [h.value,h.inclusion_center s,zero_sub,norm_neg] at t
  apply (mul_le_mul_iff_left₀ h.target_pos).mp
  linarith

public lemma outer_derivative (b : (1-‖inclusion φ ψ 0‖)^3 ≤ 16*‖deriv (inclusion φ ψ) 0‖) :
    ‖dyn c n‖*‖deriv ψ 0‖ ≤ 132^2 := by
  have t := h.central s l
  have v := (Univalent.reverse_growth h.target.analytic h.target.bij.injOn
    (mem_ball_zero_iff.mp (h.inclusion_maps s center_mem))).2
  have a := h.target_pos
  have x : ‖deriv ψ 0‖ ≤ 81/10 * ‖deriv ψ (inclusion φ ψ 0)‖ := by
    linarith [mul_le_mul_of_nonneg_right t a.le]
  have q : 99/100 ≤ 16*‖deriv (inclusion φ ψ) 0‖ := by
    have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1023/1024)
      (show 1023/1024 ≤ 1-‖inclusion φ ψ 0‖ by linarith) 3
    linarith
  have e : ‖deriv ψ 0‖ ≤ 132 * ‖deriv φ 0‖ := by
    rw [h.inclusion_deriv s,norm_mul]
    linarith [mul_le_mul_of_nonneg_left q (norm_nonneg (deriv ψ (inclusion φ ψ 0))),
      norm_nonneg (deriv ψ (inclusion φ ψ 0))]
  have r := pow_le_pow_left₀ a.le e 2
  have d := congrArg norm h.derivative
  rw [norm_mul,norm_pow] at d
  apply (mul_le_mul_iff_left₀ a).mp
  linarith [mul_le_mul_of_nonneg_left r (norm_nonneg (dyn c n))]

public lemma outer_case (b : (1-‖inclusion φ ψ 0‖)^3 ≤ 16*‖deriv (inclusion φ ψ) 0‖) :
    ‖dyn c (n+1)‖ ≤ 9 := by
  have m := h.outer_derivative s l b
  rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  linarith [mul_le_mul_of_nonneg_left l (norm_nonneg (dyn c n))]

public theorem deep_bound (p : 0 ∈ filled ((quad c)^[n+1]) U)
    (k : IsCompact (filled ((quad c)^[n+1]) U)) : ‖dyn c (n+1)‖ ≤ 65 := by
  obtain ⟨z,v,hz,m⟩ := h.extreme p k
  rcases le_total (1+‖inclusion φ ψ 0‖) (2*‖z‖^2) with e|e
  · exact (h.outer_case s l (h.edge s v hz m e)).trans (by norm_num)
  obtain ⟨x,hx,y,_,b⟩ := h.maximum p k
  have u : 1023/2048 ≤ 1-‖x‖^2 := by
    linarith [h.central s l,pow_le_pow_left₀ (norm_nonneg _) (m x hx y) 2]
  have t := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1023/2048) u 2) (norm_nonneg (dyn c (n+1)))
  linarith

end Charts

/-- This is an additional quantitative property of a restriction.
It is not part of the definition of infinite renormalizability. -/
@[expose] public def DeepReturn (c : ℂ) (n : ℕ) :=
  ∃ U V φ ψ, QuadraticLike ((quad c)^[n+1]) U V ∧ 0 ∈ filled ((quad c)^[n+1]) U ∧
    Charts c n U V φ ψ ∧ Deep c n ‖deriv ψ 0‖

variable {c : ℂ} {n : ℕ}

public lemma DeepReturn.hasReturn (u : DeepReturn c n) : HasReturn c n := by
  obtain ⟨U,V,_,_,q,p,_⟩ := u
  exact ⟨U,V,q,p⟩

public theorem DeepReturn.find (u : DeepReturn c n) (nz : critical n c ≠ 0) :
    ∃ C : ↑components, period C = n+1 ∧ score c C ≤ 18720^2 := by
  obtain ⟨_,_,_,_,q,p,h,l⟩ := u
  have a := h.deep_bound (subset_closure.trans q.inside) (l.small h.nonzero h.target_pos).le
    p q.compact
  obtain ⟨C,k,_,b⟩ := h.deep_center l nz
  exact ⟨C,k,b.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)⟩

public theorem deep_coverage (h : ∃ᶠ n : ℕ in atTop, DeepReturn c n) :
    InfiniteReturns c ∧ c ∈ exceptional ∧ Ample c := by
  have z : InfiniteReturns c := h.mono fun _ u ↦ u.hasReturn
  obtain ⟨q,inc,u⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  choose C k b using fun j ↦ (u j).find (z.no_center _)
  have i : Injective C := fun _ _ e ↦
    inc.injective (Nat.succ.inj ((k _).symm.trans ((congrArg period e).trans (k _))))
  exact ⟨z,z.exceptional_mem,ample_of_scores C i (by positivity : (0:ℝ) < 18720^2) fun j ↦
    (b j).trans (le_mul_of_one_le_right (by positivity) (by simp))⟩

public theorem deep_null :
    volume {c : ℂ | ∃ᶠ n : ℕ in atTop, DeepReturn c n} = 0 := by
  refine measure_mono_null ?_ ample_null
  intro c h
  exact ⟨(deep_coverage h).2.1.1,(deep_coverage h).2.2⟩

end
end MandelbrotArea.Periods.Renorm
