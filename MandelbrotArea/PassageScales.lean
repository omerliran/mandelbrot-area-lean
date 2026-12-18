module

public import MandelbrotArea.UniformPassage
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
# Choosing scales for the inverse branch

At a fixed small parameter scale the horizontal defect is much
smaller than that scale, and the vertical oscillation is much
smaller than its square.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open NeutralCycle
variable {c p z v x w : ℂ} {q m i n : ℕ} {r d R k : ℝ}

variable {G H : ℂ × ℂ → ℂ} {b : ℂ → ℂ} {A : ℝ}
variable {D a ρ τ s u y : ℂ} {B : ℝ}

public structure Tube (c D : ℂ) (r d B : ℝ) (H : ℂ × ℂ → ℂ) (m : ℕ) : Prop where
  cross : D ≠ 0
  radius : 0 < r
  gap : 0 < d
  height : 0 < B
  small : B ≤ r^2 / 10000000
  thin : B ≤ ‖D‖*r / 100000
  safe : B ≤ d*r / 5
  back : ∀ s z, dist s c ≤ 3*r → ‖z‖ < r → Back H m d s z
  defect : ∀ s z, dist s c ≤ 3*r → ‖z‖ < r →
    ‖s - H (s,z) - D*(s-c)‖ ≤ ‖D‖*r / 100000
  vertical : ∀ s z, dist s c ≤ r → ‖z‖ < r → ‖H (s,z) - H (s,0)‖ ≤ B

public theorem Passage.tube (h : Passage c b R d) (l : 0 < A) (N : ℕ) :
    ∃ D r B H m, 3*r < A ∧ N ≤ m ∧ Tube c D r d B H m := by
  let D := 1 - deriv b c
  have v : 0 < ‖D‖ := norm_pos_iff.mpr h.cross
  obtain ⟨u,f,t⟩ := Metric.eventually_nhds_iff.mp
    (h.analytic.differentiableAt.hasDerivAt.isLittleO.def
      (show 0 < ‖D‖ / 1000000 by positivity))
  let r := min (min A R) u / 4
  have p : 0 < r := div_pos (lt_min (lt_min l h.radius) f) (by norm_num)
  have j : 3*r < min (min A R) u := by unfold r at *; linarith
  obtain ⟨⟨y,o⟩,i⟩ := (lt_min_iff.mp j).imp_left lt_min_iff.mp
  let B := min (min (r^2 / 10000000) (‖D‖*r / 1000000)) (d*r/5)
  have dp := h.gap
  have k : 0 < B := by unfold B; positivity
  have xb : B ≤ ‖D‖*r / 1000000 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨m,H,y1,t1⟩ := h.branches (B/2) (by positivity) N
  have z1 (s z : ℂ) (hs : dist s c ≤ 3*r) (hz : ‖z‖ < r) :=
    t1 s z (hs.trans_lt o) (hz.trans (by linarith))
  refine ⟨D,r,B,H,m,y,y1,h.cross,p,dp,k,(min_le_left _ _).trans (min_le_left _ _),
    by linarith,min_le_right _ _,fun s z hs hz ↦ (z1 s z hs hz).1,
    fun s z hs hz ↦ ?_,fun s z hs hz ↦ ?_⟩
  · have e := t (hs.trans_lt i)
    rw [h.fixed,smul_eq_mul,← dist_eq_norm s c] at e
    have a := e.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    have a1 := (z1 s z hs hz).2
    rw [dist_eq_norm,norm_sub_rev] at a1
    rw [show s - H (s,z) - D*(s-c) = (b s - H (s,z)) - (b s - c - (s-c)*deriv b c) by
      unfold D; ring]
    exact (norm_sub_le _ _).trans (by linarith)
  · have e : dist s c ≤ 3*r := by linarith
    rw [← dist_eq_norm]
    apply (dist_triangle_right _ _ (b s)).trans
    exact (add_le_add (z1 _ _ e hz).2.le
      (z1 _ 0 e (by simpa using p)).2.le).trans (by linarith)

end
end MandelbrotArea.Periods.Renorm.Landing
