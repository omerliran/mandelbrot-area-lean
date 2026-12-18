module

public import MandelbrotArea.RescaleSplitDerivative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Uniform center cost from a tracked prefix and a bounded final inverse branch
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

/-- The bound is stated in terms of the derivative of the complementary
preimage evaluated at the contact. -/
public theorem Nearest.price (basis : Nearest c R n Y) (s : c ∉ attracting)
    (q : 0 < D) (v : r+D ≤ R) (t : 1 ≤ H) (e : r ≤ H*D)
    (h : dist a c + 2*D ≤ r) (l : i ≤ n) (b : 1 ≤ B)
    (u : ‖critical i c‖^2 ≤ B*dist (Y c) c)
    (d : 1 ≤ A) (f₀ : (quad c)^[i] x = 0) (f₁ : Tracks c x i A)
    (m : j ≤ n) (w : Pull c R (j+1) W) (p : W a = critical i a) :
    D * ‖centerDerivative a (i+(j+1))‖ ≤
      angleCost H B * (8*diskCost (2*H) A * ratioBound H B) * ‖mulAt a (W a) (j+1)‖^2 := by
  have U : ball a D ⊆ ball c R := ball_subset_ball' (by linarith only [q,v,h])
  have X := split_first basis.free l m (U (mem_ball_self q)) w p
  have G : Pull a D (j+1) W := ⟨w.ana.mono U,fun _ y ↦ w.ends _ (U y)⟩
  have M := basis.speed s q v t e h l b u m w p
  have J := basis.dynamic s q v t e (by linarith only [h,q] : dist a c + D ≤ r)
    l b u d f₀ f₁
  exact (center_price q G p X M).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left J (angle_pos t b).le) (sq_nonneg _))

/-- The original parameter supplies every dynamical estimate. The
center supplies only the intersection of the two indicated branches. -/
public theorem crossed (p : 0 < δ) (d : 1 ≤ A) (b : 1 ≤ B) (α : 0 < K) (β : 1 ≤ T) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c a x : ℂ} {i j n : ℕ} {R : ℝ} {W : ℂ → ℂ},
      c ∉ attracting → 0 < R → clear c R (n+1) → (1+δ)*dist a c ≤ R →
      i ≤ n → j ≤ n → (∀ y ∈ zeros c n, ‖critical i c‖^2 ≤ B * dist y c) →
      (quad c)^[i] x = 0 → Tracks c x i A →
      Pull c R (j+1) W → Ramified.Slow c (W c) (j+1) K T → W a = critical i a →
      FirstHit a (i+(j+1)) ∧ R * ‖centerDerivative a (i+(j+1))‖ ≤ M := by
  let H := 8*(1+δ)/δ
  have t : 1 ≤ H := by unfold H; rw [le_div_iff₀ p]; linarith only [p]
  have o := one_pos.trans_le t
  obtain ⟨C,_,L,_,g⟩ := Ramified.travel o.le α β
  let F := angleCost H B * (8*diskCost (2*H) A * ratioBound H B)
  have U : 0 < F := mul_pos (angle_pos t b) (mul_pos
    (mul_pos (by norm_num) (one_pos.trans_le (disk_one d))) (one_pos.trans_le (ratio_one t b)))
  refine ⟨H*(F*C^2),by positivity,?_⟩
  intro c a x i j n R W s y u h l m v E P w k Y
  let D := R/H
  have q : 0 < D := div_pos y o
  have J : R = H*D := by unfold D; rw [mul_div_cancel₀ _ o.ne']
  have G : dist a c + 7*D ≤ R := by
    rw [J] at h ⊢
    unfold H at h ⊢
    field_simp at h ⊢
    linarith only [h,mul_pos p q,mul_pos (pow_pos p 2) q]
  have N := (g s (Nat.succ_pos _) w q G J.le k.2.1 k.2.2 (mem_closedBall.mpr le_rfl :
    a ∈ closedBall c (dist a c))).2
  obtain ⟨Z,B₀⟩ := nearest y u
  have X : D * ‖centerDerivative a (i+(j+1))‖ ≤ F * ‖mulAt a (W a) (j+1)‖^2 :=
    B₀.price s q (r:=dist a c+2*D) (by linarith only [G,q]) t
      (by linarith only [G,q,J]) le_rfl l b (v _ B₀.member) d E P m w Y
  refine ⟨split_first u l m (mem_ball.mpr (by linarith only [G,q])) w Y,?_⟩
  rw [J,mul_assoc]
  exact mul_le_mul_of_nonneg_left (X.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) N 2) U.le)) o.le

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
