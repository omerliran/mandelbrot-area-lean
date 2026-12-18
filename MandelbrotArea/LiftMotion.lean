module

public import MandelbrotArea.CriticalMotion
import Ray.Analytic.Log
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
# Iterating the lift on one fixed disk

The lifted functions are square roots with their signs fixed at the
center of the disk. Distinctness survives because the images of
different marks stay different, except for the prescribed last pair.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Transverse

variable {c μ t : ℂ} {n m i j : ℕ} {R : ℝ} {f : ℕ → ℂ → ℂ}

public structure Root (c : ℂ) (R : ℝ) (f : ℕ → ℂ → ℂ) (i : ℕ) (g : ℂ → ℂ) : Prop where
  base : g 0 = critical i c
  analytic : AnalyticOnNhd ℂ g (ball 0 R)
  square : ∀ z ∈ ball (0:ℂ) R, g z ^ 2 = f (i+1) z - f 0 z

namespace Motion
variable (h : Motion c μ t n m R f)
include h

public lemma root (p : i < n) : ∃ g, Root c R f i g := by
  have a : AnalyticOnNhd ℂ (f (i+1)-f 0) (ball 0 R) :=
    fun z hz ↦ (h.analytic (i+1) p z hz).sub (h.analytic 0 (Nat.zero_le _) z hz)
  obtain ⟨g,d,_,v⟩ := a.exists_root (fun z hz ↦ sub_ne_zero.mpr
    (h.apart 0 (i+1) (Nat.succ_pos _) p z hz).symm) (by decide : 2 ≠ 0)
  have b : (g 0)^2 = (critical i c)^2 := by
    rw [← v _ h.origin,Pi.sub_apply,h.base _ p,h.base 0 (Nat.zero_le _),critical,critical,
      id_eq,add_sub_cancel_right]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp b with e|e
  · exact ⟨g,e,d,fun z hz ↦ (v z hz).symm⟩
  · exact ⟨-g,by simp [e],fun z hz ↦ (d z hz).neg,
      fun z hz ↦ by rw [Pi.neg_apply,neg_sq]; exact (v z hz).symm⟩

public lemma roots : ∃ g : ℕ → ℂ → ℂ, ∀ i < n, Root c R f i (g i) := by
  have b (i : ℕ) : ∃ g, i < n → Root c R f i g := by
    by_cases k : i < n
    · obtain ⟨g,v⟩ := h.root k
      exact ⟨g,fun _ ↦ v⟩
    · exact ⟨0,fun u ↦ (k u).elim⟩
  exact Classical.axiomOfChoice b

variable {g : ℕ → ℂ → ℂ} (w : ∀ i < n, Root c R f i (g i))
include w

public lemma root_ne (p : i < n) (l : j < n) (e : i ≠ j) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    g i z ^ 2 ≠ g j z ^ 2 := by
  rw [(w i p).square _ hz,(w j l).square _ hz,Ne,sub_left_inj]
  rcases lt_or_gt_of_ne e with k|k
  · exact h.apart _ _ (Nat.succ_lt_succ k) l _ hz
  · exact (h.apart _ _ (Nat.succ_lt_succ k) p _ hz).symm

public lemma root_nonzero (p : i < n) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) : g i z ≠ 0 := by
  intro e
  have q := (w i p).square _ hz
  rw [e,zero_pow (by decide : 2 ≠ 0)] at q
  exact (h.apart 0 (i+1) (Nat.succ_pos i) p z hz) (sub_eq_zero.mp q.symm).symm

public lemma root_bound (p : i < n) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) : ‖g i z‖ ≤ 4 := by
  have a : ‖g i z‖^2 ≤ 4+4 := by
    rw [← norm_pow,(w i p).square _ hz]
    exact (norm_sub_le _ _).trans (add_le_add (h.bound _ p z hz) (h.bound 0 (Nat.zero_le _) z hz))
  nlinarith

public lemma root_slope (p : i < n) : deriv (g i) 0 = t*μ*vector c μ i := by
  have v : (fun z ↦ g i z ^ 2) =ᶠ[𝓝 0] f (i+1)-f 0 := by
    filter_upwards [ball_mem_nhds _ h.pos] with z hz
    exact (w i p).square z hz
  have e := v.deriv_eq
  have b := ((w i p).analytic _ h.origin).differentiableAt.hasDerivAt
  have a := ((h.analytic _ p _ h.origin).differentiableAt.hasDerivAt.sub
    (h.analytic _ (Nat.zero_le _) _ h.origin).differentiableAt.hasDerivAt).deriv
  rw [(b.fun_pow 2).deriv,a,h.slope _ p,h.slope 0 (Nat.zero_le _),vector,vector,
    (w i p).base] at e
  have y := h.root_nonzero w p h.origin
  rw [(w i p).base] at y
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero y)
  norm_num at e
  linear_combination e

end Motion

end Transverse

end
end MandelbrotArea.Periods.Renorm
