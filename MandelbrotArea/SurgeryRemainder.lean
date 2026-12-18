module

public import MandelbrotArea.SurgeryEarlyCenter
public import MandelbrotArea.OrbitBlaschke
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
# Suppression of the remainder derivative at any earlier center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Terminal

variable {K T W D : Set ℂ} {q : ℕ} {η : ℝ}


public lemma remainder_bound (p : 0 < r)
    (h : ∀ z ∈ sphere (central V).val r, ‖dyn z n‖ ≤ B) :
    (r * jac V)^(n/period V) * ‖dyn (central V).val (n%period V)‖ ≤ B := by
  have t := Visits.LocalSize.orbit_bound (H:=V) (mem_ball_self p) h
  rw [dist_self,sq (0:ℝ),mul_zero,sub_zero,sq,mul_assoc r r,mul_pow, mul_assoc] at t
  exact le_of_mul_le_mul_left t (pow_pos p _)

public theorem remainder_near (f : ¬Ample c) (u : c ∉ attracting)
    (l : 0 < L) (p : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {B : ℝ} {V : ↑components},
      (central V).val ∈ closedBall c δ →
      (∀ z ∈ ball (central V).val (dist c (central V).val/L), ‖dyn z n‖ ≤ B) →
      C^(n/period V) * ‖dyn (central V).val (n%period V)‖ ≤ B := by
  obtain ⟨δ,d,h⟩ := cost_near f u (show 0 < C*(2*L) by positivity)
  refine ⟨δ,d,fun {n B V} x k ↦ ?_⟩
  let r := dist c (central V).val/(2*L)
  have y := Visits.center_dist_pos u V
  have v : 0 < r := div_pos y (by positivity)
  have t : r < dist c (central V).val/L := div_lt_div_of_pos_left y l (by linarith)
  have j : C ≤ r * jac V := by
    unfold r
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact (h V x).le
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le j _) (norm_nonneg _)).trans
    (remainder_bound v (fun _ m ↦ k _ (closedBall_subset_ball t (sphere_subset_closedBall m))))

public lemma at_remainder (V : ↑components) (n : ℕ) :
    point (central V).val 0 (n%period V) = point (central V).val 0 n := by
  have h : IsPeriodicPt (quad (central V).val) (period V) 0 := Tower.central_point V
  exact h.iterate_mod_apply _

end Terminal

end
end MandelbrotArea.Periods.Surgery
