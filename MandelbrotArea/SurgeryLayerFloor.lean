module

public import MandelbrotArea.SurgeryLayerWeight
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Ray.Koebe.Koebe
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
# The cost bounds the negative part of the signed sum unconditionally
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Layer

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d : ℝ}


public lemma floor (u : c ∉ attracting) (H : ↑components) :
    1 ≤ 4 * (dist c (central H).val * jac H) := by
  have h := Approach.univalent H
  have m : jac H * ‖deriv (Dirichlet.g H) 0‖ = 1 := by
    have a := congrArg norm (inverseBranch (central H)).derivative
    rw [norm_mul,norm_one] at a
    rw [show jac H = ‖centerDerivative (central H).val (Periods.index (central H))‖ from by
      rw [Periods.index,central_spec]; rfl]
    exact a
  have n : c ∉ Dirichlet.g H '' ball 0 1 := by
    rw [Dirichlet.image]
    exact outside_component u H
  have r : 1*‖deriv (Dirichlet.g H) 0‖/4 ≤ dist c (Dirichlet.g H 0) :=
    le_of_not_gt fun q ↦ n (koebe_quarter' h.ana h.inj (mem_ball.mpr q))
  rw [show Dirichlet.g H 0 = (central H).val from (inverseBranch _).center] at r
  linarith only [m,mul_le_mul_of_nonneg_left r (jac_pos H).le]

public lemma lower (u : c ∉ attracting) (a : 1 ≤ C) (m : Low c C n)
    (t : period H ≤ n) (v : dist c (central H).val ≤ R) :
    -(3 * times n H) ≤ Real.log C + loss c C n R (dist c (central H).val) +
      sum c n H (disk c n R) := by
  have y := Real.log_nonneg (floor u H)
  rw [Real.log_mul (by norm_num) (mul_pos (center_dist_pos u H) (jac_pos H)).ne'] at y
  apply le_trans _ (signed u a m t v)
  have b := Real.log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ))
  linarith only [mul_le_mul_of_nonneg_left (show (-3:ℝ) ≤
    Real.log (dist c (central H).val * jac H) by linarith only [y,b]) (times_nonneg n H)]

end Layer

end
end MandelbrotArea.Periods.Surgery
