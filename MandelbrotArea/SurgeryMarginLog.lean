module

public import MandelbrotArea.SurgeryMarginInner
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
# A linear bound for the logarithmic multiplier contribution
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Margin

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T u h₀ : ℝ}


public lemma scaled (s : c ∉ attracting) (h : Schottky.clear c d n)
    (l : dist c (Dirichlet.g H z) < d) (v : ‖z‖ < 1) (k : period H ≤ n) :
    n*(d-dist c (Dirichlet.g H z))*(1-‖z‖) ≤ 10^24*d*period H*‖z‖ := by
  have p := dist_nonneg.trans_lt l
  have b := Nat.cast_nonneg (α:=ℝ) (period H)
  have q := mul_nonneg p.le b
  rcases le_or_gt ‖z‖ (1/64) with y|y
  · have j := increment H (by linarith only [y] : ‖z‖ ≤ 1/2)
    have e : d-dist c (Dirichlet.g H z) ≤ 16*‖z‖*Edge.radius H := by
      linarith only [j,Threshold.away h k,dist_triangle c (Dirichlet.g H z) (central H).val]
    have a := weighted_radius s h l y
    have w := mul_le_mul_of_nonneg_right (Approach.period_lower k).le (Edge.pos H).le
    have f : (n:ℝ)*Edge.radius H ≤ 24*10^21*d*period H := by
      linarith only [w,mul_le_mul_of_nonneg_right a b]
    refine le_trans (mul_le_of_le_one_right
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr l.le))
      (sub_le_self _ (norm_nonneg z))) ?_
    linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_left f (norm_nonneg z),mul_nonneg q (norm_nonneg z)]
  have t := multiplier s h l v
  have r := mul_le_mul_of_nonneg_right (Approach.period_lower k).le
    (mul_nonneg (sub_nonneg.mpr l.le) (sub_nonneg.mpr v.le))
  linarith only [mul_le_mul_of_nonneg_right t b,r,mul_le_mul_of_nonneg_left y.le q,q]

public theorem logarithm (s : c ∉ attracting) (h : Schottky.clear c d n)
    (l : dist c (Dirichlet.g H z) < d) (v : ‖z‖ < 1) (k : period H ≤ n) :
    n*(d-dist c (Dirichlet.g H z))*(-Real.log ‖z‖) ≤ 10^24*d*period H := by
  have a := scaled s h l v k
  have u : 0 < ‖z‖ := by
    by_contra! j
    have e := norm_eq_zero.mp (le_antisymm j (norm_nonneg _))
    rw [e,show Dirichlet.g H 0 = (central H).val from (inverseBranch _).center] at l
    exact l.not_ge (Threshold.away h k)
  have r := Real.log_le_sub_one_of_pos (inv_pos.mpr u)
  rw [Real.log_inv] at r
  have j := mul_le_mul_of_nonneg_right r u.le
  rw [sub_mul,inv_mul_cancel₀ u.ne',one_mul] at j
  apply le_of_mul_le_mul_right _ u
  rw [mul_assoc _ (-Real.log ‖z‖)]
  exact (mul_le_mul_of_nonneg_left j
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr l.le))).trans a

end Margin

end
end MandelbrotArea.Periods.Surgery
