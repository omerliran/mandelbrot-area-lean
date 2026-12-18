module

public import MandelbrotArea.MarkedWeight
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
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The derivative at the precritical end of the inverted chart
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


public lemma Mark.slope (d : Mark f c v ρ) :
    ‖deriv (turn f c v ρ) 0‖ * (dist (f 0) c)^2 ≤ ρ*‖deriv f 0‖ := by
  have h := (d.sheet.ana _ (d.sub (mem_ball_self one_pos))).differentiableAt.hasDerivAt
  have e := h.comp 0 ((hasDerivAt_id' (0:ℂ)).const_mul v)
  have q := d.sep (z:=0) (by simp)
  have b := (hasDerivAt_const _ (ρ:ℂ)).fun_div (e.sub_const c) q
  change ‖deriv (fun z ↦ (ρ:ℂ) / ((f ∘ (fun x ↦ v*x)) z-c)) 0‖ * _ ≤ _
  rw [b.deriv]
  simp only [comp_apply,mul_one,mul_zero,zero_mul,zero_sub,norm_div,norm_neg,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg d.pos.le,norm_pow,dist_eq_norm] at q ⊢
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr q)),← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg d.pos.le (norm_nonneg _)) d.lt.le

public lemma Mark.origin (d : Mark f c v ρ) (m : ρ ≤ 2 * dist (f 0) c)
    (y : Paid (turn f c v ρ) a) :
    a * (dist (f 0) c)^2 ≤ ρ * ‖deriv f 0‖ :=
  le_trans (mul_le_mul_of_nonneg_right (y.at_origin d.turns (d.size m))
    (sq_nonneg _)) d.slope

end
end MandelbrotArea.Univalent
