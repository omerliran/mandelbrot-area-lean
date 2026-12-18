module

public import MandelbrotArea.HalfPlaneCut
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
public import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Removing a half disk with the inverse Joukowski map
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent.Cut
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


@[expose] public def outer (a : ℝ) (z : ℂ) := (z + Complex.sqrt (z^2+4*(a:ℂ)^2))/2

public lemma radicand (t : 0 < z.re) (a : ℝ) : z^2+4*(a:ℂ)^2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  simp only [pow_two,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.add_im,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat]
  by_cases e : z.im = 0
  · left
    rw [e]
    nlinarith [sq_nonneg a]
  right
  intro h
  have w : z.re * z.im = 0 := by linarith
  exact mul_ne_zero t.ne' e w

public lemma outer_ana (t : 0 < z.re) (a : ℝ) : AnalyticAt ℂ (outer a) z := by
  have h := Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane
    _ (radicand t a)
  have b : AnalyticAt ℂ (fun w ↦ w^2+4*(a:ℂ)^2) z :=
    (analyticAt_id.pow 2).add analyticAt_const
  exact (analyticAt_id.add (h.comp (f:=fun w ↦ w^2+4*(a:ℂ)^2) b)).div analyticAt_const (by norm_num : (2:ℂ) ≠ 0)

public lemma outer_right (t : 0 < z.re) (a : ℝ) : 0 < (outer a z).re := by
  rw [outer,Complex.div_re,Complex.add_re,Complex.sqrt,Complex.cpow_inv_two_re,
    Complex.re_ofNat,Complex.im_ofNat,mul_zero,zero_div,add_zero]
  exact div_pos (by positivity) (Complex.normSq_pos.mpr (by norm_num))

public lemma outer_ne (t : 0 < z.re) (a : ℝ) : outer a z ≠ 0 := by
  have b := outer_right t a
  intro h
  simp [h] at b

public lemma outer_eq (t : 0 < z.re) (a : ℝ) :
    outer a z - (a:ℂ)^2/outer a z = z := by
  have b := outer_ne t a
  have h : (Complex.sqrt (z^2 + 4*(a:ℂ)^2))^2 = z^2+4*(a:ℂ)^2 := by
    have e := Complex.slitPlane_ne_zero (radicand t a)
    rw [sqrt_eq_exp e,pow_two (Complex.exp _),← Complex.exp_add,add_halves,Complex.exp_log e]
  rw [← mul_left_inj' b,sub_mul,div_mul_cancel₀ _ b]
  unfold outer
  linear_combination h/4

public lemma outer_large (t : 0 < z.re) (a : ℝ) : a < ‖outer a z‖ := by
  have u := outer_eq t a
  have e := outer_right t a
  have p := Complex.normSq_pos.mpr (outer_ne t a)
  have d := congrArg Complex.re u
  rw [Complex.sub_re,Complex.div_re,← Complex.ofReal_pow,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,zero_div,add_zero,sub_eq_iff_eq_add] at d
  have v : a^2 * (outer a z).re / Complex.normSq (outer a z) < (outer a z).re := by
    linarith only [t,d]
  rw [div_lt_iff₀ p, mul_comm _ (Complex.normSq _),mul_lt_mul_iff_left₀ e,
    Complex.normSq_eq_norm_sq] at v
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) v

public lemma outer_inj (p : 0 < z.re) (t : 0 < w.re) (e : outer a z = outer a w) : z = w := by
  calc
    _ = outer a z - (a:ℂ)^2/outer a z := (outer_eq p a).symm
    _ = w := by rw [e,outer_eq t]

end
end MandelbrotArea.Univalent.Cut
