module

public import MandelbrotArea.SurgeryShieldResponse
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
# Schottky estimate retaining the logarithm of the target ratio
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


public lemma absolute_log (p : 0 < r) (q : 0 < t) (b : 0 < B)
    (h : r ≤ B*t) (j : t ≤ B*r) : |Real.log (r/t)| ≤ Real.log B := by
  have v := Real.log_le_log p h
  have k := Real.log_le_log q j
  rw [Real.log_mul b.ne' q.ne'] at v
  rw [Real.log_mul b.ne' p.ne'] at k
  rw [Real.log_div p.ne' q.ne',abs_le]
  constructor <;> linarith only [v,k]

public lemma speed (a : AnalyticOnNhd ℂ f (ball x R)) (p : 0 < R)
    (r : ∀ z ∈ ball x R, f z ≠ y) (s : ∀ z ∈ ball x R, f z ≠ w)
    (d : w ≠ y) (b : 0 < B) (h : dist (f x) y ≤ B*dist w y)
    (j : dist w y ≤ B*dist (f x) y) :
    R*‖deriv f x‖ ≤ 1056*dist (f x) y * (Real.log B+12) := by
  let g := fun z ↦ (f z-y)/(w-y)
  have t := sub_ne_zero.mpr d
  have q : AnalyticOnNhd ℂ g (ball x R) := fun z u ↦
    ((a z u).sub analyticAt_const).div analyticAt_const t
  have m (z) (u : z ∈ ball x R) : g z ≠ 0 := div_ne_zero (sub_ne_zero.mpr (r z u)) t
  have n (z) (u : z ∈ ball x R) : g z ≠ 1 := fun e ↦
    s z u (sub_left_inj.mp ((div_eq_one_iff_eq t).mp e))
  have k := Schottky.schottky q p m n
  have v : deriv g x = deriv f x / (w-y) :=
    (((a _ (mem_ball_self p)).differentiableAt.hasDerivAt.sub_const y).div_const (w-y)).deriv
  have M := dist_pos.mpr (r _ (mem_ball_self p))
  have D := dist_pos.mpr d
  rw [v,norm_div,← dist_eq_norm,show g x = _ from rfl,norm_div,
    ← dist_eq_norm,← dist_eq_norm] at k
  have e := k.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (absolute_log M D b h j) 12) (by positivity))
  rw [← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div] at e
  exact (div_le_div_iff_of_pos_right D).mp e

public lemma spatial (h : 0 < L) (b : 0 < C) (t : mark i c ≠ f c)
    (u : mark (i+m) c ≠ f c) (v : w ≠ f c) (a : (quad c)^[j] (f c) = 0)
    (e : (quad c)^[k] w = 0) (l : j ≤ q) (m₀ : k ≤ q)
    (r : ∀ z, ∀ d ≤ q+m, (quad c)^[d] z = 0 →
      dist (f c) (mark i c) ≤ L*dist z (mark i c))
    (d : dist (mark (i+m) c) (f c) ≤ C*dist w (f c))
    (y : dist w (f c) ≤ C*dist (mark (i+m) c) (f c)) :
    ‖response i m f c‖ ≤ 1056*L*(Real.log C+12) := by
  let R := dist (f c) (mark i c)/L
  have P : 0 < R := div_pos (dist_pos.mpr t.symm) h
  have J (z) (s : z ∈ ball (mark i c) R) (j) (l : j ≤ q) (x) (u : (quad c)^[j] x = 0) :
      (quad c)^[m] z ≠ x := by
    intro E
    apply ((lt_div_iff₀' h).mp (mem_ball.mp s)).not_ge
    apply r _ (j+m) (by omega)
    rw [iterate_add_apply,E,u]
  have D := speed (f:=(quad c)^[m]) (fun z _ ↦ iterate_entire _ _ z (mem_univ _)) P
    (fun z s ↦ J z s _ l _ a) (fun z s ↦ J z s _ m₀ _ e) v b
    (by rw [forward]; exact d) (by rw [forward]; exact y)
  unfold R at D
  rw [forward,(state _ _ _).2.deriv,div_mul_eq_mul_div,div_le_iff₀ h,dist_comm (f c)] at D
  rw [norm_response,div_le_iff₀ (dist_pos.mpr u)]
  change ‖(orbit c (mark i c) m).2‖ * _ ≤ _
  linarith only [D]

end Shield

end
end MandelbrotArea.Periods.Surgery
