module

public import MandelbrotArea.SurgeryStripMinimum
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Reverse comparison with the same center for the Harnack disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Strip

open Visits
open scoped Classical
open Crowd Circuit
open Expansion

variable {H G : ↑components} {D d α β T u h₀ : ℝ}


public theorem reverse (p : 0 < r) (b : 0 < B)
    (u : AnalyticOnNhd ℂ f (ball c r)) (h : ∀ x ∈ ball c r, 1 ≤ B * ‖f x‖)
    (q : ‖f y‖ ≤ C) (v : dist c y < r)
    (k : 2*(1+Real.log (B*C)) * dist c y ≤ A*(r-dist c y)) :
    ‖f c‖ ≤ Real.exp A * ‖f y‖ := by
  let s := dist c y/r
  have d : 0 ≤ s := by unfold s; positivity
  have l : s < 1 := (div_lt_one p).mpr v
  have e : y ∈ closedBall c (s*r) := by
    rw [mem_closedBall,dist_comm,show s*r = dist c y from div_mul_cancel₀ _ p.ne']
  have m := mem_ball_self (x:=c) p
  have w := closedBall_subset_ball (mul_lt_of_lt_one_left p l) e
  have t (x) (a : x ∈ ball c r) : 0 < ‖f x‖ :=
    pos_of_mul_pos_right (one_pos.trans_le (h x a)) b.le
  obtain ⟨g,j,_,z⟩ := u.exists_log fun x a ↦ norm_pos_iff.mp (t x a)
  let H := fun x ↦ g x + ((1 + Real.log B : ℝ) : ℂ)
  have y₀ (x) (a : x ∈ ball c r) : (H x).re = 1 + Real.log B + Real.log ‖f x‖ := by
    unfold H
    rw [Complex.add_re,Complex.ofReal_re,z _ a,Complex.norm_exp,Real.log_exp,add_comm]
  have f₀ : ∀ x ∈ ball c r, 0 < (H x).re := by
    intro x a
    have t₀ := Real.log_nonneg (h x a)
    rw [Real.log_mul b.ne' (t x a).ne'] at t₀
    rw [y₀ _ a]
    linarith only [t₀]
  have j₀ := Terminal.half_plane (g:=H) p d l (fun x a ↦ (j x a).add analyticAt_const)
    f₀ e
  rw [y₀ _ m,y₀ _ w] at j₀
  have a := mul_le_mul_of_nonneg_right j₀ p.le
  have E := t y w
  rw [Real.log_mul b.ne' (E.trans_le q).ne'] at k
  rw [← Real.log_le_log_iff (t c m) (by positivity),Real.log_mul (by positivity)
    E.ne',Real.log_exp]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr v)
  unfold s at a
  field_simp at a
  linarith only [a,k,mul_le_mul_of_nonneg_left (Real.log_le_log E q)
    (dist_nonneg (x:=c) (y:=y))]

end Strip

end
end MandelbrotArea.Periods.Surgery
