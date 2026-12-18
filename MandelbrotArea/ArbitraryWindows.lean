module

public import MandelbrotArea.InverseResidual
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Small standard windows near the entire boundary

Every boundary disk contains a complete standard window. Its
return period can be required to exceed any prescribed cutoff.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open NeutralCycle
variable {c p z v x w : ℂ} {q m i n : ℕ} {r d R k : ℝ}

variable {G H : ℂ × ℂ → ℂ} {b : ℂ → ℂ} {A : ℝ}
variable {D a ρ τ s u y : ℂ} {B : ℝ}
variable {W : Window}

namespace Prepared
variable (h : Prepared W c D r d B H m)
include h

public lemma identify (hs : ‖s‖ ≤ 4) (hy : ‖y‖ ≤ 21)
    (e : H (W.param s,W.r*y) = W.r^2*u+W.param s) : W.flat s u = y := by
  have a := (h.back _ _ (h.inside hs) (h.target hy)).value
  rw [e] at a
  rw [Window.flat,h.period,Nat.add_sub_cancel,div_eq_iff W.rp,mul_comm y]
  exact a

public theorem good : W.Good := by
  refine ⟨h.identify (by norm_num) (by norm_num) ?_,fun s u hs hu ↦ ?_,
    fun s z hs hz i hi w ↦ ?_⟩
  · simpa only [Window.param,mul_zero,zero_add,add_zero] using h.diagonal
  · obtain ⟨y,t,l,e⟩ := h.solve hs hu
    rw [Window.err,h.identify hs l e]
    exact t
  · obtain ⟨y,_,l,e⟩ := h.solve hs (u := z^2) (by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg z) hz 2).trans (by norm_num))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [h.period] at w
    rw [iterate_succ_apply,quad,mul_pow,← e]
    exact h.gap_scale.trans ((h.back _ _ (h.inside hs) (h.target l)).gap j
      (Nat.lt_of_succ_lt_succ w))

end Prepared

public theorem Base.windows (h : Base c q) (p : 0 < r) (N : ℕ) :
    ∃ W : Window, N < W.q ∧ W.Good ∧ W.box ⊆ ball c r := by
  obtain ⟨_,_,_,o⟩ := h.passage
  obtain ⟨_,_,_,_,_,s,t,g⟩ := o.tube p N
  obtain ⟨W,b⟩ := g.prepare
  exact ⟨W,by rw [b.period]; omega,b.good,b.box.trans (closedBall_subset_ball s)⟩

public theorem windows (a : c ∈ frontier M) (p : 0 < r) (N : ℕ) :
    ∃ W : Window, N < W.q ∧ W.Good ∧ W.box ⊆ ball c r := by
  obtain ⟨x,t,_,b⟩ := dense_base a (half_pos p)
  obtain ⟨W,i,g,k⟩ := b.windows (half_pos p) N
  exact ⟨W,i,g,k.trans (ball_subset_ball' (by linarith [mem_ball.mp t,dist_comm x c]))⟩

end
end MandelbrotArea.Periods.Renorm.Landing
