module

public import MandelbrotArea.SurgeryHorizonTransport
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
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
# Derivative estimate for an iterate omitting two marked points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

public lemma log_cost (p : 0 < t) (b : 1 ≤ B) (q : t ≤ B) :
    t*(|Real.log t|+12) ≤ 13*B^2 := by
  have h := one_pos.trans_le b
  have j : t ≤ B^2 := q.trans (by nlinarith only [b])
  have d : 1 ≤ B^2 := b.trans (by nlinarith only [b])
  rcases le_total 0 (Real.log t) with k|k
  · rw [abs_of_nonneg k]
    linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos p) p.le,j,p,
      pow_le_pow_left₀ p.le q 2]
  rw [abs_of_nonpos k]
  have y := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at y
  have e := mul_le_mul_of_nonneg_left y p.le
  rw [mul_sub,mul_inv_cancel₀ p.ne'] at e
  linarith only [e,j,d,p]

public lemma relative_speed (a : AnalyticOnNhd ℂ f (ball c R)) (p : 0 < R)
    (k : ∀ z ∈ ball c R, f z ≠ c) (u : ∀ z ∈ ball c R, f z ≠ y)
    (e : y ≠ c) (b : 1 ≤ B) (h : dist (f c) c ≤ B*dist y c) :
    R*‖deriv f c‖ ≤ 13728*B^2*dist y c := by
  have t := sub_ne_zero.mpr e
  let g := fun z ↦ (f z-c)/(y-c)
  have d : AnalyticOnNhd ℂ g (ball c R) := fun z l ↦
    ((a z l).sub analyticAt_const).div analyticAt_const t
  have r (z) (l : z ∈ ball c R) : g z ≠ 0 := div_ne_zero (sub_ne_zero.mpr (k z l)) t
  have q (z) (l : z ∈ ball c R) : g z ≠ 1 := fun m ↦
    u z l (sub_left_inj.mp ((div_eq_one_iff_eq t).mp m))
  have j : ‖g c‖ ≤ B := by
    rw [show g c = _ from rfl,norm_div,div_le_iff₀ (norm_pos_iff.mpr t),
      ← dist_eq_norm,← dist_eq_norm]
    exact h
  have w := log_cost (norm_pos_iff.mpr (r _ (mem_ball_self p))) b j
  have m := Schottky.schottky d p r q
  have y₀ : R*‖deriv g c‖ ≤ 13728*B^2 := by linarith only [w,m]
  have v : deriv g c = deriv f c / (y-c) :=
    (((a _ (mem_ball_self p)).differentiableAt.hasDerivAt.sub_const c).div_const (y-c)).deriv
  rwa [v,norm_div,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr t),
    ← dist_eq_norm] at y₀

end Horizon

end
end MandelbrotArea.Periods.Surgery
