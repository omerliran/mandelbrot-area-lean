module

public import MandelbrotArea.SurgeryShieldOmit
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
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
# A zero-free derivative yields an invariant disk with a logarithmic loss
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shield

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture


@[expose] public def loss (B : ℝ) := 200000000*(8*(1+Real.log (cap B)))

public lemma loss_large (b : 1 ≤ B) : 1 ≤ loss B := by
  unfold loss
  linarith only [Real.log_nonneg (cap_large b)]

public lemma stable_slope (r : 0 < R) (b : 1 ≤ B)
    (a : AnalyticOnNhd ℂ g (ball x (safe R/2)))
    (l : ∀ z ∈ ball x (safe R/2), g z ≠ 0)
    (u : ∀ z ∈ ball x (safe R/2), ‖g z‖ < cap B)
    (q : ‖g x‖ ≤ 1/32) (m : z ∈ ball x (R/loss B)) :
    ‖g z‖ ≤ 1 := by
  have j := Real.log_nonneg (cap_large b)
  let s := 1/(8*(1+Real.log (cap B)))
  have v : 0 < s := by unfold s; positivity
  have y : s*(8*(1+Real.log (cap B))) = 1 := div_mul_cancel₀ _ (by positivity)
  have h : s < 1 := by linarith only [y,mul_nonneg v.le j]
  have w : R/loss B = s*(safe R/2) := by
    rw [loss,safe]
    unfold s
    field_simp
    ring
  have p := half_pos (safe_pos r)
  rw [w] at m
  have e := Terminal.harnack p v.le h a l u (ball_subset_closedBall m)
  by_contra! t
  have k := Real.log_pos t
  have i := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (l _ (mem_ball_self p)))
  linarith only [e,y,k,mul_pos v k,v,mul_le_mul_of_nonneg_left (i.trans
    (sub_le_sub q le_rfl)) (sub_nonneg.mpr h.le)]

public theorem stable (a : AnalyticOnNhd ℂ f (ball x R)) (r : 0 < R)
    (l : ∀ z ∈ ball x R, f z ≠ 0) (u : ∀ z ∈ ball x R, f z ≠ y) (d : f x = x)
    (b : 1 ≤ B) (v : ‖x‖ ≤ B * ‖y‖) (q : ‖y‖ ≤ B * ‖x‖) (j : ‖x‖ ≤ B * R)
    (k : ∀ z ∈ ball x R, deriv f z ≠ 0) (e : ‖deriv f x‖ ≤ 1/32) :
    MapsTo f (ball x (R/loss B)) (ball x (R/loss B)) := by
  have m := one_pos.trans_le (loss_large b)
  have t : ball x (safe R/2) ⊆ ball x R := ball_subset_ball
    (by rw [safe]; linarith only [r])
  have s : ball x (R/loss B) ⊆ ball x R :=
    ball_subset_ball (div_le_self r.le (loss_large b))
  have h (z) (w : z ∈ ball x (R/loss B)) : ‖deriv f z‖ ≤ 1 :=
    stable_slope r b (fun z hz ↦ (a _ (t hz)).deriv) (fun z hz ↦ k _ (t hz))
      (fun z hz ↦ cap_deriv a r l u d b v q j hz) e w
  intro z hz
  have w := (convex_ball x (R/loss B)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ (a _ (s hz)).differentiableAt) h (mem_ball_self (div_pos r m)) hz
  rw [d,one_mul,← dist_eq_norm,← dist_eq_norm] at w
  exact mem_ball.mpr (w.trans_lt (mem_ball.mp hz))

end Shield

end
end MandelbrotArea.Periods.Surgery
