module

public import MandelbrotArea.SurgeryLanding
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Only one derivative of whole returns is needed to pay for a center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Tower

open Envelope

variable {q : ℕ} {W : Set ℂ}

/-- The index of the only tail needed at a center of period divisible
by q is a multiple of q itself. -/
public lemma remainder (p : 0 < q) (v : q ∣ period V) (m : ℕ) :
    ∃ j ≤ m, (m*q)%period V = j*q := by
  have h : q ∣ (m*q)%period V := Nat.dvd_of_mod_eq_zero (by
    rw [Nat.mod_mod_of_dvd _ v,Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)])
  obtain ⟨j,r⟩ := h
  rw [mul_comm q j] at r
  exact ⟨j,Nat.le_of_mul_le_mul_right (show j*q ≤ m*q by rw [← r]; exact Nat.mod_le _ _) p,r⟩

public lemma price_disk (v : period V ≤ n) (d : 0 < r) (b : 0 ≤ B)
    (h : ∀ t ∈ ball (central V).val r, ‖tail n (n%period V) t‖ ≤ B^(n/period V)) :
    r * jac V ≤ 2*B := by
  let g := fun z : ℂ ↦ (central V).val + ((r/2:ℝ):ℂ)*z
  have a : AnalyticOnNhd ℂ g (closedBall 0 1) :=
    fun _ _ ↦ analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have t : MapsTo g (sphere 0 1) (ball (central V).val r) := by
    intro z m
    have u : ‖z‖ = 1 := by simpa using m
    rw [mem_ball,dist_eq_norm]
    unfold g
    rw [add_sub_cancel_left,norm_mul,u,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (half_pos d).le]
    exact half_lt_self d
  have k := tail_score v a (by simp [g]) b (fun _ m ↦ h _ (t m))
  have y : HasDerivAt g ((r/2:ℝ):ℂ) 0 := by
    simpa only [mul_one] using!
      (((hasDerivAt_id' (0:ℂ)).const_mul ((r/2:ℝ):ℂ)).const_add (central V).val)
  rw [y.deriv,Complex.norm_real,Real.norm_of_nonneg (half_pos d).le] at k
  linarith

public theorem one_tail (u : c ∉ attracting) (v : period V ≤ n)
    (a : AnalyticOnNhd ℂ f (ball 0 1)) (i : InjOn f (ball 0 1)) (p : f 0 = c)
    (d : ‖w‖ ≤ s) (l : s < 1) (k : f w = (central V).val)
    (b : 0 ≤ B) (h : ∀ z ∈ ball (0:ℂ) 1, ‖tail n (n%period V) (f z)‖ ≤ B^(n/period V)) :
    dist c (central V).val * jac V ≤ 2*B/thickness s := by
  have y := chart_thick a i d d l
  rw [k,p,dist_comm] at y
  have t := thickness_pos l
  rw [le_div_iff₀' t,← mul_assoc]
  apply price_disk v (mul_pos t (Visits.center_dist_pos u V)) b
  intro x m
  obtain ⟨z,q,rfl⟩ := y m
  exact h z (ball_subset_ball (by linarith) q)

end Tower

end
end MandelbrotArea.Periods.Surgery
