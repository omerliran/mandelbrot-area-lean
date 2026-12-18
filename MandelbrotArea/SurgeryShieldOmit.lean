module

public import MandelbrotArea.SurgeryShieldTail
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
# Derivative size from omission of a precritical pair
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


public lemma large_bound (a : AnalyticOnNhd ℂ f (ball x R)) (r : 0 < R)
    (l : ∀ z ∈ ball x R, f z ≠ 0) (u : ∀ z ∈ ball x R, f z ≠ y) (d : f x = x)
    (b : 1 ≤ B) (v : ‖x‖ ≤ B * ‖y‖) (q : ‖y‖ ≤ B * ‖x‖) (j : ‖x‖ ≤ B * R)
    (m : z ∈ ball x (safe R)) :
    ‖f z‖ ≤ 3*B^4 * R := by
  have e : 0 < ‖x‖ := norm_pos_iff.mpr (d ▸ l _ (mem_ball_self r))
  have p := one_pos.trans_le b
  have t := pos_of_mul_pos_right (e.trans_le v) p.le
  have y₀ := norm_pos_iff.mp t
  have o : AnalyticOnNhd ℂ (fun w ↦ f w / y) (ball x R) :=
    fun _ h ↦ (a _ h).div analyticAt_const y₀
  have i := omitted_bound o r (fun _ h ↦ div_ne_zero (l _ h) y₀)
    (fun _ h k ↦ u _ h ((div_eq_one_iff_eq y₀).mp k)) b
    (by rw [d,norm_div,div_le_iff₀ t]; exact v) m
  rw [norm_div,div_le_iff₀ t] at i
  have h := q.trans (mul_le_mul_of_nonneg_left j p.le)
  linarith only [i,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3*B^2)]

@[expose] public def cap (B : ℝ) := 10000000000*B^4

public lemma cap_large (b : 1 ≤ B) : 1 ≤ cap B := by
  unfold cap
  linarith only [one_le_pow₀ (n:=4) b]

public lemma cap_deriv (a : AnalyticOnNhd ℂ f (ball x R)) (r : 0 < R)
    (l : ∀ z ∈ ball x R, f z ≠ 0) (u : ∀ z ∈ ball x R, f z ≠ y) (d : f x = x)
    (b : 1 ≤ B) (v : ‖x‖ ≤ B * ‖y‖) (q : ‖y‖ ≤ B * ‖x‖) (j : ‖x‖ ≤ B * R)
    (m : z ∈ ball x (safe R/2)) :
    ‖deriv f z‖ < cap B := by
  have p := one_pos.trans_le b
  have t : ball z (safe R/2) ⊆ ball x (safe R) := ball_subset_ball'
    (by linarith only [mem_ball.mp m])
  have e : MapsTo f (ball z (safe R/2)) (closedBall (f z) (6*B^4*R)) := by
    intro w h
    rw [mem_closedBall,dist_eq_norm]
    apply (norm_sub_le _ _).trans
    linarith only [large_bound a r l u d b v q j (t h),
      large_bound a r l u d b v q j (t (mem_ball_self (half_pos (safe_pos r))))]
  apply (Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun w h ↦ (a _ (safe_sub r (t h))).differentiableAt.differentiableWithinAt)
    e (half_pos (safe_pos r))).trans_lt
  rw [div_lt_iff₀ (half_pos (safe_pos r)),safe,cap]
  linarith only [mul_pos (pow_pos p 4) r]

end Shield

end
end MandelbrotArea.Periods.Surgery
