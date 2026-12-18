module

public import MandelbrotArea.Centers
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Propagation of smallness from a disk

Iterate divided differences at the common center. At each step a
bound on a disk can be replaced by half as much at points in its
concentric quarter, at the price of a term controlled by the bound
on an arbitrarily small fixed inner disk.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

variable {f : ℂ → ℂ}

public lemma slope_bound (h : AnalyticOnNhd ℂ f (ball a R)) (p : 0 < R)
    (u : ∀ z ∈ ball a R, ‖f z‖ ≤ A) (m : z ∈ ball a R) :
    ‖dslope f a z‖ ≤ 2*A/R := by
  refine Complex.norm_dslope_le_div_of_mapsTo_ball h.differentiableOn ?_ m
  intro x hx
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [u _ hx,u a (mem_ball_self p)])

public theorem propagation_cost (a : ℂ) (p : 0 < r) (l : r ≤ R) (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ K ≤ (1+R/(2*r))^j ∧ ∀ f : ℂ → ℂ, ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      AnalyticOnNhd ℂ f (ball a R) → (∀ z ∈ ball a R, ‖f z‖ ≤ A) →
      (∀ z ∈ ball a r, ‖f z‖ ≤ B) → ∀ z ∈ ball a (R/4), ‖f z‖ ≤ A / 2^j + K*B := by
  have y := p.trans_le l
  have sub : ball a (R/4) ⊆ ball a R := ball_subset_ball (by linarith)
  induction j with
  | zero =>
    refine ⟨1,one_pos,by simp,fun f A B _ b _ u _ z hz ↦ ?_⟩
    simpa using (u z (sub hz)).trans (le_add_of_nonneg_right b : A ≤ A+B)
  | succ j ih =>
    obtain ⟨K,hK,cost,h⟩ := ih
    have w₁ : 1 ≤ (1+R/(2*r))^j := one_le_pow₀ (by
      exact le_add_of_nonneg_right (by positivity))
    have w₂ : 1+K*R/(2*r) ≤ (1+R/(2*r))^(j+1) := by
      rw [pow_succ,mul_add,mul_one,mul_div_assoc]
      exact add_le_add w₁ (mul_le_mul_of_nonneg_right cost (by positivity))
    refine ⟨1+K*R/(2*r),by positivity,w₂,fun f A B hA hB u v w z hz ↦ ?_⟩
    have t := h (dslope f a) (2*A/R) (2*B/r) (by positivity) (by positivity)
      (fun x hx ↦ (u x hx).dslope) (fun x hx ↦ slope_bound u y v hx)
      (fun x hx ↦ slope_bound (u.mono (ball_subset_ball l)) p w hx) z hz
    have e := sub_smul_dslope f a z
    rw [smul_eq_mul] at e
    have g := mul_le_mul (mem_ball.mp hz).le t (norm_nonneg _) (by positivity)
    rw [dist_eq_norm,← norm_mul,e] at g
    have b := norm_sub_norm_le (f z) (f a)
    have eq : R/4*(2*A/R/2^j+K*(2*B/r)) + B = A/2^(j+1)+(1+K*R/(2*r))*B := by
      rw [pow_succ]
      field_simp
      ring
    linarith [w _ (mem_ball_self p)]

public theorem propagation (a : ℂ) (p : 0 < r) (l : r ≤ R) (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : ℂ → ℂ, ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      AnalyticOnNhd ℂ f (ball a R) → (∀ z ∈ ball a R, ‖f z‖ ≤ A) →
      (∀ z ∈ ball a r, ‖f z‖ ≤ B) → ∀ z ∈ ball a (R/4), ‖f z‖ ≤ A / 2^j + K*B := by
  obtain ⟨K,h,_,g⟩ := propagation_cost a p l j
  exact ⟨K,h,g⟩

public lemma from_real (p : 0 < R) (b : 0 < B) (h : AnalyticOnNhd ℂ f (ball a R))
    (e : f a = 0) (u : ∀ z ∈ ball a R, (f z).re ≤ B) (v : z ∈ ball a (R/2)) :
    ‖f z‖ ≤ 2*B := by
  let g := fun x ↦ f (x+a)
  have l (x) (hx : x ∈ ball (0:ℂ) R) : x+a ∈ ball a R := by
    simpa [mem_ball,dist_eq_norm] using hx
  have d : DifferentiableOn ℂ g (ball 0 R) := fun x hx ↦
    ((h _ (l x hx)).differentiableAt.comp x (differentiableAt_id.add_const a)).differentiableWithinAt
  have t : ‖z-a‖ < R/2 := by rwa [mem_ball,dist_eq_norm] at v
  have s := Complex.borelCaratheodory_zero b d (fun x hx ↦ u _ (l x hx)) p
    (mem_ball_zero_iff.mpr (by linarith : ‖z-a‖ < R)) (by simpa [g] using e)
  simp only [g,sub_add_cancel] at s
  exact s.trans ((div_le_iff₀ (by linarith : 0 < R-‖z-a‖)).mpr (by nlinarith))

end
end MandelbrotArea.Periods.CenterCount
