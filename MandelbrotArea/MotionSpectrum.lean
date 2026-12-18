module

public import MandelbrotArea.LiftMotion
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
# Exclusion of expanding eigenvectors

Repeated pullback of an expanding motion would violate the analytic
derivative estimate at the first mark. This gives a zero-free region
for the polynomial testing the critical relation.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Transverse

variable {c μ t : ℂ} {n m : ℕ} {R : ℝ} {f : ℕ → ℂ → ℂ}

public lemma Motion.lift (h : Motion c μ t n m R f) (p : Post c n m)
    (v : vector c μ n = -vector c μ m) : ∃ g, Motion c μ (t*μ) n m R g := by
  obtain ⟨g,a⟩ := h.roots
  have finish (l : m < n ∨ m = n) :
      ∃ u : ℂ → ℂ, u 0 = critical n c ∧ AnalyticOnNhd ℂ u (ball 0 R) ∧
        deriv u 0 = t*μ*vector c μ n ∧ (∀ z ∈ ball (0:ℂ) R, ‖u z‖ ≤ 4) ∧
        (∀ i < n, ∀ z ∈ ball (0:ℂ) R, g i z ≠ u z) ∧
        (m < n → ∀ z, u z = -g m z) ∧ (m = n → ∀ z, u z = 0) := by
    rcases l with l|l
    · refine ⟨-g m,by rw [Pi.neg_apply,(a _ l).base,← p.link],
        fun z hz ↦ ((a _ l).analytic z hz).neg,?_,?_,?_,fun _ _ ↦ rfl,fun e ↦ (l.ne e).elim⟩
      · rw [((a _ l).analytic 0 h.origin).differentiableAt.hasDerivAt.neg.deriv,
          h.root_slope a l,v,mul_neg]
      · intro z hz
        rw [Pi.neg_apply,norm_neg]
        exact h.root_bound a l hz
      · intro i k z hz e
        rw [Pi.neg_apply] at e
        by_cases w : i = m
        · subst i
          exact h.root_nonzero a l hz (neg_eq_self.mp e.symm)
        · exact h.root_ne a k l w hz (by rw [e,neg_sq])
    · subst m
      refine ⟨fun _ ↦ 0,(neg_eq_self.mp p.link.symm).symm,
        fun _ _ ↦ analyticAt_const,?_,by intros; norm_num,
        fun i k _ hz ↦ h.root_nonzero a k hz,fun e ↦ (lt_irrefl _ e).elim,fun _ _ ↦ rfl⟩
      rw [neg_eq_self.mp v.symm,mul_zero,deriv_const]
  obtain ⟨u,b,d,l,s,e,k,z⟩ := finish p.order.lt_or_eq
  let G (i : ℕ) := if i < n then g i else u
  have small {i : ℕ} (w : i < n) : G i = g i := ite_eq_left w
  have endG : G n = u := ite_eq_right (lt_irrefl _)
  refine ⟨G,h.pos,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rcases hi.lt_or_eq with j|rfl
    · rw [small j,(a _ j).base]
    · rw [endG,b]
  · intro i hi
    rcases hi.lt_or_eq with j|rfl
    · rw [small j]; exact (a _ j).analytic
    · rw [endG]; exact d
  · intro i hi
    rcases hi.lt_or_eq with j|rfl
    · rw [small j,h.root_slope a j]
    · rw [endG,l]
  · intro i j w r y hy
    have i1 := w.trans_le r
    rw [small i1]
    rcases r.lt_or_eq with j1|rfl
    · rw [small j1]
      exact fun t ↦ h.root_ne a i1 j1 w.ne hy (by rw [t])
    · rw [endG]; exact e i i1 y hy
  · intro i hi y hy
    rcases hi.lt_or_eq with j|rfl
    · rw [small j]; exact h.root_bound a j hy
    · rw [endG]; exact s _ hy
  · intro y _
    rw [endG]
    rcases p.order.lt_or_eq with j|j
    · rw [small j,k j]
    · rw [j,endG,z j,neg_zero]

namespace Post
variable (p : Post c n m)
include p

public theorem no_expansion (h : 1 < ‖μ‖) : vector c μ n ≠ -vector c μ m := by
  intro v
  obtain ⟨r,g,t⟩ := p.start v
  have u (k : ℕ) : ∃ f, Motion c μ (μ^k) n m r f := by
    induction k with
    | zero => rw [pow_zero]; exact ⟨g,t⟩
    | succ k ih =>
      obtain ⟨f,b⟩ := ih
      rw [pow_succ]
      exact b.lift p v
  obtain ⟨k,w⟩ := pow_unbounded_of_one_lt (8/r) h
  obtain ⟨_,j⟩ := u k
  exact w.not_ge (by rw [← norm_pow]; exact j.slope_bound)

end Post

end Transverse

end
end MandelbrotArea.Periods.Renorm
